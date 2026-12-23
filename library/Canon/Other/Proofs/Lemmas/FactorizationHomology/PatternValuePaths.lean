import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValue
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Values of paths of families on which little changes

A path on which the positions and the arguments of the framings move continuously and the order
stays goes to the identity of the value. A path with one moment before and after which this is so
goes to the value of a small move from that moment.

## Main results

* `Canon.GluingPattern.patternValue_map_of_continuous`: no change.
* `Canon.GluingPattern.exists_patternValue_map_eq_moveValue`: one change.
-/

open CategoryTheory MonoidalCategory Complex Set Topology Filter
open scoped unitInterval

noncomputable section

namespace Canon

/-- A small change of argument makes no turn. -/
theorem turnCount_eq_zero {f g : ℂ} (hf : f ≠ 0) (h : ‖g - f‖ < ‖f‖)
    (ha : |arg g - arg f| < Real.pi / 2) : turnCount f g = 0 := by
  have hg : g ≠ 0 := fun e => by simp [e] at h
  have e := arg_add_arg_div hf hg
  have b := abs_lt.1 (abs_arg_div_lt hf h)
  rw [abs_lt] at ha
  rw [zsmul_eq_mul] at e
  have hp := Real.pi_pos
  have h₁ : (turnCount f g : ℝ) < 1 := by nlinarith
  have h₂ : (-1 : ℝ) < turnCount f g := by nlinarith
  have : turnCount f g < 1 ∧ -1 < turnCount f g := ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  omega

/-- The straight path between two times. -/
def timeSegment (s t : I) : Path s t where
  toFun u := ⟨AffineMap.lineMap (s : ℝ) (t : ℝ) (u : ℝ),
    (convex_Icc (0 : ℝ) 1).lineMap_mem s.2 t.2 u.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem timeSegment_mem_Icc {s t : I} (h : s ≤ t) (u : I) : timeSegment s t u ∈ Icc s t :=
  (convex_Icc (s : ℝ) (t : ℝ)).lineMap_mem (left_mem_Icc.2 h) (right_mem_Icc.2 h) u.2

namespace GluingPattern

open ListedMove

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  [BalancedBraided A] {a : Mon A} {n r : ℕ} {P : GluingPattern n}
  {J : Fin n → (freeModule a ≅ freeModule a)}

/-- The positions of a tuple of families and the arguments of the framings are continuous. -/
structure MovesContinuously {Z : Type*} [TopologicalSpace Z] (f : Z → P.PointFamily r)
    (S : Set Z) : Prop where
  /-- The positions. -/
  position : ∀ i, ContinuousOn (fun z => P.position ((f z).point i)) S
  /-- The arguments. -/
  arg : ∀ i, ContinuousOn (fun z => arg ((f z).framing i)) S

variable (hJ : P.JumpsExchange J)

include hJ in
theorem patternValue_obj_eq {c c' : P.PointFamily r} (h : P.order c = P.order c') :
    (patternValue J hJ r).obj ⟨c⟩ = (patternValue J hJ r).obj ⟨c'⟩ :=
  congrArg (value a) (by rw [keyList_key, keyList_key, h])

/-- A map of the unit interval into families with continuous positions and arguments and one
order. -/
theorem map_of_continuous (f : C(I, P.PointFamily r)) (hf : MovesContinuously f univ)
    (hord : ∀ t, P.order (f t) = P.order (f 0)) (u : FundamentalGroupoid.mk (0 : I) ⟶ ⟨1⟩) :
    (patternValue J hJ r).map ((FundamentalGroupoid.map f).map u) =
      eqToHom (patternValue_obj_eq hJ (hord 1).symm) := by
  let G := FundamentalGroupoid.map f ⋙ patternValue J hJ r
  let H : FundamentalGroupoid I ⥤ (Fin r → A) ⥤ (actionMonad a A).Algebra :=
    (Functor.const _).obj ((patternValue J hJ r).obj ⟨f 0⟩)
  let app : ∀ x, G.obj ⟨x⟩ ⟶ H.obj ⟨x⟩ := fun x => eqToHom (patternValue_obj_eq hJ (hord x))
  let U : I → Set I := fun x => f ⁻¹' interior (P.moveNhd (f x)) ∩
    {y | ∀ i, dist (P.position ((f y).point i)) (P.position ((f x).point i)) < P.radius (f x) ∧
      |arg ((f y).framing i) - arg ((f x).framing i)| < Real.pi / 2}
  have hU : ∀ x, U x ∈ 𝓝 x := fun x => by
    refine inter_mem (f.continuous.continuousAt.preimage_mem_nhds
      (interior_mem_nhds.2 (P.moveNhd_mem_nhds (f x)))) (eventually_all.2 fun i => ?_)
    have h₁ := ((continuousOn_univ.1 (hf.position i)).tendsto x).eventually
      (Metric.ball_mem_nhds _ (P.isRadius_radius (f x)).pos)
    have h₂ := ((continuousOn_univ.1 (hf.arg i)).tendsto x).eventually
      (Metric.ball_mem_nhds _ (half_pos Real.pi_pos))
    exact (h₁.and h₂).mono fun y hy => ⟨hy.1, hy.2⟩
  have h : ∀ (x y : I) (q : Path x y), range q ⊆ U x →
      G.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk q) ≫ app y =
        app x ≫ H.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk q) := by
    intro x y q hq
    obtain ⟨hy, hd⟩ := hq ⟨1, q.target⟩
    have hj : ∀ i, P.jumps (f x) (f y) i = none := fun i => jumps_eq (interior_subset hy)
      (o := none) trivial (lt_of_lt_of_le (hd i).1
        (by linarith [(P.isRadius_radius (f x)).le_quarter]))
    have ht : turns (f x) (f y) = 0 := funext fun i => turnCount_eq_zero ((f x).2.2 i)
      (((interior_subset hy) i).2.trans_le (by linarith [norm_nonneg ((f x).framing i)])) (hd i).2
    have hk : keyList (P.key (f x)) = keyList (P.key (f y)) := by
      rw [keyList_key, keyList_key, hord x, hord y]
    have e : G.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk q) =
        (moveValue J (f x) (f y)).hom :=
      patternValue_map_short J hJ (q.map f.continuous) fun z ⟨t, ht⟩ =>
        ht ▸ (hq ⟨t, rfl⟩).1
    rw [e, moveValue_of_jumps_eq_none J hj, ht, turnValue_zero, braid_eq_eqToIso hk]
    have key : ∀ {X Y Z : (Fin r → A) ⥤ (actionMonad a A).Algebra} (h : X = Y) (h' : Y = Z)
        (h'' : X = Z), (Iso.refl X ≪≫ eqToIso h).hom ≫ eqToHom h' = eqToHom h'' ≫ 𝟙 Z := by
      intro X Y Z h h' h''
      subst h h'
      simp
    exact key _ _ _
  have e := (natTransOfShortPaths U hU app h).naturality u
  simp only [H, Functor.const_obj_map] at e
  erw [Category.comp_id] at e
  have e' : (patternValue J hJ r).map ((FundamentalGroupoid.map f).map u) ≫ app 1 = app 0 := e
  have key : ∀ {X Y Z : (Fin r → A) ⥤ (actionMonad a A).Algebra} (g : X ⟶ Y) (h : Y = Z)
      (h' : X = Z) (h'' : X = Y), g ≫ eqToHom h = eqToHom h' → g = eqToHom h'' := by
    intro X Y Z g h h' h'' e
    subst h''
    subst h
    simpa using e
  exact key _ _ _ _ e'

include hJ in
/-- A path without any change goes to the identity of the value. -/
theorem patternValue_map_of_continuous {c c' : P.PointFamily r} (p : Path c c')
    (hp : MovesContinuously p univ) (hord : ∀ t, P.order (p t) = P.order c)
    (h : P.order c = P.order c') :
    (patternValue J hJ r).map (X := ⟨c⟩) (Y := ⟨c'⟩) (Path.Homotopic.Quotient.mk p) =
      eqToHom (patternValue_obj_eq hJ h) := by
  obtain ⟨f, hc, hc'⟩ := p
  subst hc hc'
  exact map_of_continuous hJ f hp hord (Path.Homotopic.Quotient.mk ⟨ContinuousMap.id I, rfl, rfl⟩)

omit [BraidedCategory A] [BalancedBraided A] in
theorem MovesContinuously.comp {f : I → P.PointFamily r} {S : Set I}
    (hf : MovesContinuously f S) {g : I → I} (hg : Continuous g) (h : ∀ u, g u ∈ S) :
    MovesContinuously (f ∘ g) univ :=
  ⟨fun i => (hf.position i).comp hg.continuousOn fun u _ => h u,
    fun i => (hf.arg i).comp hg.continuousOn fun u _ => h u⟩

include hJ in
/-- A path with one change goes to the value of a small move from the moment of the change. -/
theorem exists_patternValue_map_eq_moveValue {c c' : P.PointFamily r} (p : Path c c') {t₀ : I}
    (ht : t₀ < 1) (hp₀ : MovesContinuously p (Iic t₀)) (hp₁ : MovesContinuously p (Ioi t₀))
    (h₀ : ∀ t, t ≤ t₀ → P.order (p t) = P.order c)
    (h₁ : ∀ t, t₀ < t → P.order (p t) = P.order c') :
    ∃ t₁, t₀ < t₁ ∧ p t₁ ∈ P.moveNhd (p t₀) ∧
      ∀ (e₀ : keyValue a (P.key c) = keyValue a (P.key (p t₀)))
        (e₁ : keyValue a (P.key (p t₁)) = keyValue a (P.key c')),
        (patternValue J hJ r).map (X := ⟨c⟩) (Y := ⟨c'⟩) (Path.Homotopic.Quotient.mk p) =
          eqToHom e₀ ≫ (moveValue J (p t₀) (p t₁)).hom ≫ eqToHom e₁ := by
  obtain ⟨f, hc, hc'⟩ := p
  subst hc hc'
  change MovesContinuously f _ at hp₀ hp₁
  change ∀ t, _ → P.order (f t) = _ at h₀ h₁
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (f.continuous.continuousAt.preimage_mem_nhds
    (interior_mem_nhds.2 (P.moveNhd_mem_nhds (f t₀))) : _ ∈ 𝓝 t₀)
  have ht' : (t₀ : ℝ) < 1 := ht
  let t₁ : I := ⟨min 1 (t₀ + δ / 2),
    le_min zero_le_one (by linarith [t₀.2.1]), min_le_left _ _⟩
  have ht₁ : t₀ < t₁ := lt_min ht' (by linarith)
  have hnear : ∀ u, f (timeSegment t₀ t₁ u) ∈ interior (P.moveNhd (f t₀)) := fun u => by
    obtain ⟨a₀, a₁⟩ := timeSegment_mem_Icc ht₁.le u
    refine hball ?_
    have b : ((timeSegment t₀ t₁ u : I) : ℝ) ≤ t₀ + δ / 2 := le_trans a₁ (min_le_right _ _)
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 (show (t₀ : ℝ) ≤ _ from a₀))]
    linarith
  refine ⟨t₁, ht₁, ?_, fun e₀ e₁ => ?_⟩
  · show f t₁ ∈ P.moveNhd (f t₀)
    simpa using interior_subset (hnear 1)
  let G := FundamentalGroupoid.map f ⋙ patternValue J hJ r
  let seg : ∀ s t : I, FundamentalGroupoid.mk s ⟶ ⟨t⟩ := fun s t =>
    Path.Homotopic.Quotient.mk (timeSegment s t)
  have hI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have split : (Path.Homotopic.Quotient.mk ⟨ContinuousMap.id I, rfl, rfl⟩ :
      FundamentalGroupoid.mk (0 : I) ⟶ ⟨1⟩) = seg 0 t₀ ≫ seg t₀ t₁ ≫ seg t₁ 1 :=
    Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic _
      ((timeSegment 0 t₀).trans ((timeSegment t₀ t₁).trans (timeSegment t₁ 1))))
  have a₀ : G.map (seg 0 t₀) = eqToHom e₀ :=
    patternValue_map_of_continuous hJ ((timeSegment 0 t₀).map f.continuous)
      (hp₀.comp (timeSegment 0 t₀).continuous fun u =>
        (timeSegment_mem_Icc (show (0 : I) ≤ t₀ from t₀.2.1) u).2)
      (fun u => h₀ _ (timeSegment_mem_Icc (show (0 : I) ≤ t₀ from t₀.2.1) u).2)
      (h₀ t₀ le_rfl).symm
  have am : G.map (seg t₀ t₁) = (moveValue J (f t₀) (f t₁)).hom :=
    patternValue_map_short J hJ ((timeSegment t₀ t₁).map f.continuous) fun z ⟨u, hu⟩ =>
      hu ▸ hnear u
  have a₁ : G.map (seg t₁ 1) = eqToHom e₁ :=
    patternValue_map_of_continuous hJ ((timeSegment t₁ 1).map f.continuous)
      (hp₁.comp (timeSegment t₁ 1).continuous fun u =>
        lt_of_lt_of_le ht₁ (timeSegment_mem_Icc (show t₁ ≤ 1 from t₁.2.2) u).1)
      (fun u => (h₁ _ (lt_of_lt_of_le ht₁
        (timeSegment_mem_Icc (show t₁ ≤ 1 from t₁.2.2) u).1)).trans (h₁ t₁ ht₁).symm)
      (h₁ t₁ ht₁)
  have e := congrArg G.map split
  rw [G.map_comp, G.map_comp, a₀, am, a₁] at e
  exact e

end GluingPattern

end Canon

end
