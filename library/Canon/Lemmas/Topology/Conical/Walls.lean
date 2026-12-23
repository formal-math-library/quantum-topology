import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Topology.Conical.AtlasOfBasics
import Canon.Lemmas.Topology.Conical.LinearCoordinates

/-!
# Basics around a wall

The open cone over a set of signs is the part of the line on these sides of zero, so its product
with a Euclidean space is the part of a half-space, or of both, at a hyperplane.  An open embedding
of such basics is conically smooth if it and its inverse are smooth up to the hyperplane.

## Main definitions

* `Topology.OpenCone.height`: the open cone over a set of signs, as a part of the line.

## Main results

* `Topology.isSmoothOpenEmbedding_off_locus`, `Topology.isSmoothOpenEmbedding_of_sides`.
-/

open Set Filter
open scoped NNReal ContDiff

noncomputable section

namespace Topology

variable {s s' : Set ℤˣ}

/-- The open cone over a set of signs is the part of the line on these sides of zero. -/
def OpenCone.height : OpenCone s → ℝ :=
  extend fun k => ((k.1 : ℤ) : ℝ)

open OpenCone (height)

/-- The height is a linear coordinate. -/
theorem OpenCone.isLinear_height : IsLinear (height (s := s)) :=
  isLinear_extend continuous_of_discreteTopology
    (Int.cast_injective.comp (Units.val_injective.comp Subtype.val_injective)) fun k => by
      rcases Int.units_eq_one_or k.1 with h | h <;> simp [h]

/-- The heights are those on the given sides of zero. -/
theorem OpenCone.mem_range_height_iff {h : ℝ} :
    h ∈ range (height (s := s)) ↔ (1 ∈ s ∨ h ≤ 0) ∧ (-1 ∈ s ∨ 0 ≤ h) := by
  constructor
  · rintro ⟨c, rfl⟩
    rcases eq_apex_or_eq_mk c with rfl | ⟨t, k, ht, rfl⟩
    · exact ⟨.inr le_rfl, .inr le_rfl⟩
    · rcases Int.units_eq_one_or k.1 with hk | hk
      · exact ⟨.inl (hk ▸ k.2), .inr (by simp [height, extend, mk, hk])⟩
      · exact ⟨.inr (by simp [height, extend, mk, hk]), .inl (hk ▸ k.2)⟩
  · rintro ⟨h₂, h₃⟩
    rcases lt_trichotomy h 0 with h₀ | rfl | h₀
    · exact ⟨mk (-h).toNNReal ⟨-1, h₃.resolve_right h₀.not_ge⟩, by
        simp [height, extend, mk, h₀.le]⟩
    · exact ⟨apex, rfl⟩
    · exact ⟨mk h.toNNReal ⟨1, h₂.resolve_right h₀.not_ge⟩, by simp [height, extend, mk, h₀.le]⟩

/-- A function that is smooth on the sides `s` of a hyperplane, up to the hyperplane, agrees there
near a point of the hyperplane with a function that is smooth on an open set. -/
theorem exists_contDiffOn_of_sides {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E × ℝ → F} {O : Set (E × ℝ)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f (O ∩ {y | y.2 ∈ range (height (s := s))})) {p : E} (hp : (p, 0) ∈ O) :
    ∃ (g : E × ℝ → F) (O' : Set (E × ℝ)), IsOpen O' ∧ (p, 0) ∈ O' ∧ ContDiffOn ℝ ∞ g O' ∧
      ∀ y ∈ O', y.2 ∈ range (height (s := s)) → g y = f y := by
  simp only [OpenCone.mem_range_height_iff] at hf ⊢
  by_cases hp1 : 1 ∈ s <;> by_cases hm1 : -1 ∈ s <;>
    simp only [hp1, hm1, true_or, false_or, and_true, true_and] at hf ⊢
  · exact ⟨f, O, hO, hp, hf.mono fun y hy => ⟨hy, trivial⟩, fun _ _ _ => rfl⟩
  · exact SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
      (ContinuousLinearMap.snd ℝ E ℝ) (e := (0, 1)) rfl hf (hO.mem_nhds hp)
  · obtain ⟨g, O', hO', h⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
      (-ContinuousLinearMap.snd ℝ E ℝ) (e := (0, -1)) (a := 0) (f := f) (by simp)
      (hf.mono fun y hy => ⟨hy.1, by simpa using hy.2⟩) (hO.mem_nhds hp)
    exact ⟨g, O', hO', h.1, h.2.1, fun y hy h' => h.2.2 y hy (by simpa using h')⟩
  · refine ⟨fun y => f (y.1, 0), {y | (y.1, 0) ∈ O}, hO.preimage (by fun_prop), hp,
      hf.comp (by fun_prop) fun y hy => ⟨hy, le_rfl, le_rfl⟩, fun y _ h => ?_⟩
    rw [← le_antisymm h.1 h.2]

/-- A map between basics that is smooth on the sides of the cone-locus, up to the cone-locus, which
it keeps, is `C^k` along the cone-locus for every `k`. -/
theorem ConicallyContDiffAlong.of_sides {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set (E × OpenCone s)} (hU : IsOpen U) {g : E × OpenCone s → F × OpenCone s'}
    {f : E × ℝ → F × ℝ} (hf : ContDiffOn ℝ ∞ f (Prod.map id height '' U))
    (h : ∀ x ∈ U, f (x.1, height x.2) = ((g x).1, height (g x).2))
    (hg : ∀ p, (p, OpenCone.apex) ∈ U → (g (p, OpenCone.apex)).2 = OpenCone.apex) (k : ℕ) :
    ConicallyContDiffAlong k E F U g := by
  have he := IsInducing.id.prodMap (X := E)
    (OpenCone.isLinear_height (s := s)).isClosedEmbedding.isInducing
  have he' := IsInducing.id.prodMap (X := F)
    (OpenCone.isLinear_height (s := s')).isClosedEmbedding.isInducing
  refine of_local hU (he'.continuousOn_iff.2 ((hf.continuousOn.comp he.continuous.continuousOn
    fun x hx => mem_image_of_mem _ hx).congr fun x hx => (h x hx).symm)) fun p hp => ?_
  obtain ⟨O, hO, rfl⟩ := he.isOpen_iff.1 hU
  obtain ⟨f', O', hO', hp', hf', h'⟩ := exists_contDiffOn_of_sides (s := s) (f := f) hO
    (hf.mono fun y ⟨hy, c, hc⟩ =>
      have e : Prod.map (id : E → E) height (y.1, c) = y := Prod.ext rfl hc
      ⟨(y.1, c), (congrArg (· ∈ O) e).mpr hy, e⟩) (p := p) hp
  refine ⟨_, hO'.preimage he.continuous, hp', of_isLinear OpenCone.isLinear_height
    OpenCone.isLinear_height (hU.inter (hO'.preimage he.continuous)) hO' hf'
      (fun x hx => ⟨hx.2, ?_⟩) fun p hp => hg p hp.1⟩
  exact (h' _ hx.2 (mem_range_self _)).trans (h x hx.1)

open Conical

/-- An open embedding of a Euclidean space in a basic, off the cone-locus, is conically smooth if it
and its inverse are smooth. -/
theorem isSmoothOpenEmbedding_off_locus {L : StratifiedSpace.{0}} [IsEmpty L.carrier]
    (b : ConicallySmoothStructure L) {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × OpenCone L.carrier → EuclideanSpace ℝ (Fin n) × OpenCone s}
    (hf : IsOpenEmbedding f) (hne : ∀ x, (f x).2 ≠ OpenCone.apex)
    (hs : ContDiff ℝ ∞ fun p =>
      ((f (p, OpenCone.apex)).1, height (f (p, OpenCone.apex)).2))
    {g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiffOn ℝ ∞ g (range fun x => ((f x).1, height (f x).2)))
    (hgf : ∀ x, g ((f x).1, height (f x).2) = x.1) :
    conicallySmoothLevel.IsSmoothOpenEmbedding b (finiteSet s).str (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) f := by
  have hx (x : EuclideanSpace ℝ (Fin m) × OpenCone L.carrier) : x = (x.1, OpenCone.apex) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  have hmk (x : EuclideanSpace ℝ (Fin m) × OpenCone L.carrier) :
      ∃ (t : ℝ≥0) (k : s), 0 < t ∧ (f x).2 = OpenCone.mk t k ∧ height (f x).2 = t * (k.1 : ℤ) :=
    ((OpenCone.eq_apex_or_eq_mk _).resolve_left (hne x)).imp fun t ⟨k, h, hk⟩ =>
      ⟨k, h, hk, congrArg height hk⟩
  have hkk (k : ℤˣ) : ((k : ℤ) : ℝ) * (k : ℤ) = 1 := mod_cast Int.units_coe_mul_self k
  -- the image lies on one side
  obtain ⟨t₀, k, ht₀, -, hk₀⟩ := hmk (0, OpenCone.apex)
  have hw : Continuous fun p => height (f (p, OpenCone.apex)).2 * (k.1 : ℤ) :=
    hs.continuous.snd.mul continuous_const
  have hpos (p : EuclideanSpace ℝ (Fin m)) : 0 < height (f (p, OpenCone.apex)).2 * (k.1 : ℤ) := by
    by_contra! hp
    obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge hw ⟨p, hp⟩
      ⟨0, by rw [hk₀, mul_assoc, hkk, mul_one]; exact t₀.2⟩
    obtain ⟨t, l, ht, -, hl⟩ := hmk (q, OpenCone.apex)
    have hne (k : ℤˣ) : ((k : ℤ) : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one (hkk k)
    exact mul_ne_zero (hl ▸ mul_ne_zero (NNReal.coe_pos.2 ht).ne' (hne l)) (hne k) hq
  have hfk (x) : (f x).2 = OpenCone.mk (height (f x).2 * (k.1 : ℤ)).toNNReal k := by
    obtain ⟨t, l, ht, hl, hl'⟩ := hmk x
    have h := hpos x.1
    rw [← hx, hl', mul_assoc] at h
    obtain rfl : l = k := Subtype.ext <| by
      by_contra hlk
      rw [Int.units_ne_iff_eq_neg.1 hlk, Units.val_neg, Int.cast_neg, neg_mul, hkk] at h
      simp at h
    rw [hl', mul_assoc, hkk, mul_one, Real.toNNReal_coe, hl]
  let χ : BasicChart ConicallySmoothStructure (finiteStratifiedSpace s) :=
    BasicChart.mapStr (fun _ => ConicalLevel.toStructure 1) (pointChart k)
  have hχ : χ ∈ (finiteSet s).charts :=
    mem_image_of_mem _ ((exists_finiteSet s).choose_spec ⟨k, rfl⟩)
  have : IsEmpty χ.link.carrier := isEmpty_link_of_mem hχ
  let l : EuclideanSpace ℝ (Fin (n + (1 + χ.dim))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin χ.dim) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hc := ((finiteSet s).str.isSmoothOpenEmbedding_coneChart_comp hχ l).1
  let h (x : EuclideanSpace ℝ (Fin m) × OpenCone L.carrier) :
      EuclideanSpace ℝ (Fin (n + (1 + χ.dim))) × OpenCone χ.link.carrier :=
    (l.symm ((f x).1, Real.log (height (f x).2 * (k.1 : ℤ)), 0), OpenCone.apex)
  have hh : (fun z => χ.coneChart (EuclideanSpace ℝ (Fin n)) (l z.1, z.2)) ∘ h = f := by
    funext x
    refine Prod.ext ?_ ((congrArg (fun t : ℝ => OpenCone.mk t.toNNReal k) ?_).trans (hfk x).symm)
    · simp [h, BasicChart.coneChart]
    · have h' := hpos x.1
      rw [← hx] at h'
      exact (congrArg (fun y => Real.exp y.2.1)
        (l.apply_symm_apply ((f x).1, _, 0))).trans (Real.exp_log h')
  rw [← hh]
  have hho : IsOpenEmbedding h := .of_comp _ hc.1 (hh.symm ▸ hf)
  refine isSmoothOpenEmbedding_comp hc ⟨hho, smoothOn_of_contDiffOn b χ.str isOpen_univ ?_,
    fun g' hg' => smoothOn_of_contDiffOn χ.str b hho.isOpen_range ?_⟩
  · exact (l.symm.contDiff.comp (hs.fst.prodMk
      (((hs.snd.mul contDiff_const).log fun p => (hpos p).ne').prodMk contDiff_const))).contDiffOn
  · have hr (p) (hp : (p, OpenCone.apex) ∈ range h) : ∃ x, h x = (p, OpenCone.apex) ∧
        ((l p).1, Real.exp (l p).2.1 * (k.1 : ℤ)) = ((f x).1, height (f x).2) := by
      obtain ⟨x, hx'⟩ := hp
      obtain rfl : l.symm _ = p := congrArg Prod.fst hx'
      have h' := hpos x.1
      rw [← hx] at h'
      refine ⟨x, hx', ?_⟩
      rw [l.apply_symm_apply, Real.exp_log h', mul_assoc, hkk, mul_one]
    refine (hg.comp (f := fun p => ((l p).1, Real.exp (l p).2.1 * (k.1 : ℤ))) (ContDiff.contDiffOn
      (l.contDiff.fst.prodMk (l.contDiff.snd.fst.exp.mul contDiff_const))) fun p hp => ?_).congr
        fun p hp => ?_
    · obtain ⟨x, -, hx'⟩ := hr p hp
      exact ⟨x, hx'.symm⟩
    · obtain ⟨x, hx', hx''⟩ := hr p hp
      rw [← hx', hg' x, Function.comp_apply, hx'', hgf]

/-- An open embedding of basics that takes exactly the cone-locus to the cone-locus is conically
smooth if it and its inverse are smooth on the sides of the cone-locus, up to the cone-locus. -/
theorem isSmoothOpenEmbedding_of_sides {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × OpenCone s → EuclideanSpace ℝ (Fin n) × OpenCone s'}
    (hf : IsOpenEmbedding f) (hapex : ∀ x, (f x).2 = OpenCone.apex ↔ x.2 = OpenCone.apex)
    {u : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : ContDiffOn ℝ ∞ u (range (Prod.map id (height (s := s)))))
    (huf : ∀ x, u (x.1, height x.2) = ((f x).1, height (f x).2))
    {v : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin m) × ℝ}
    (hv : ContDiffOn ℝ ∞ v (range fun x => ((f x).1, height (f x).2)))
    (hvf : ∀ x, v ((f x).1, height (f x).2) = (x.1, height x.2)) :
    conicallySmoothLevel.IsSmoothOpenEmbedding (finiteSet s).str (finiteSet s').str
      (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) f := by
  refine isSmoothOpenEmbedding_of_along (Y := finiteSet s) (Z := finiteSet s') hf hapex
    (fun ψ hψ => ?_) (fun k => ?_) fun g hg k => ?_
  · have : IsEmpty ψ.link.carrier := isEmpty_link_of_mem hψ
    have hψe := (finiteSet s).str.isOpenEmbedding_map hψ
    have : DiscreteTopology (finiteSet s).carrier := inferInstanceAs (DiscreteTopology s)
    obtain ⟨k, hk⟩ : ∃ k : s, ∀ x, ψ.map x = k := ⟨ψ.map (0, OpenCone.apex), fun x =>
      PreconnectedSpace.constant inferInstance hψe.continuous⟩
    have hs (w : EuclideanSpace ℝ (Fin ψ.dim)) : w = 0 := congrArg Prod.fst
      (hψe.injective ((hk (w, OpenCone.apex)).trans (hk (0, OpenCone.apex)).symm))
    let e : EuclideanSpace ℝ (Fin (m + (1 + ψ.dim))) ≃L[ℝ]
        EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin ψ.dim) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    have hkk : ((k.1 : ℤ) : ℝ) * (k.1 : ℤ) = 1 := mod_cast Int.units_coe_mul_self k.1
    have hq (x) : ((ψ.coneChart (EuclideanSpace ℝ (Fin m)) x).1,
        height (ψ.coneChart (EuclideanSpace ℝ (Fin m)) x).2) =
          (x.1.1, Real.exp x.1.2.1 * (k.1 : ℤ)) :=
      Prod.ext rfl (congrArg₂ (fun (t : ℝ) (k : s) => t * (k.1 : ℤ))
        (Real.coe_toNNReal _ (Real.exp_pos _).le) (hk _))
    have hvq (x) := (hvf (ψ.coneChart _ x)).trans (hq x)
    have hvk (x) : (v ((f (ψ.coneChart _ x)).1, height (f (ψ.coneChart _ x)).2)).2 * (k.1 : ℤ) =
        Real.exp x.1.2.1 := by
      rw [hvq, mul_assoc, hkk, mul_one]
    refine ⟨_, e, isSmoothOpenEmbedding_off_locus ψ.str (hf.comp
      ((finiteSet s).str.isSmoothOpenEmbedding_coneChart_comp hψ e).1.1)
        (fun x hx => ψ.snd_coneChart_ne_apex _ ((hapex _).1 hx)) ?_ (g := fun y =>
          e.symm ((v y).1, Real.log ((v y).2 * (k.1 : ℤ)), 0)) ?_ fun x => ?_⟩
    · have hu' : ContDiff ℝ ∞ fun p => u ((e p).1, Real.exp (e p).2.1 * (k.1 : ℤ)) :=
        hu.comp_contDiff (e.contDiff.fst.prodMk (e.contDiff.snd.fst.exp.mul contDiff_const))
          fun p => ⟨_, hq (e p, OpenCone.apex)⟩
      exact (funext fun p => (congrArg u (hq (e p, OpenCone.apex)).symm).trans (huf _) :
        (fun p => u ((e p).1, Real.exp (e p).2.1 * (k.1 : ℤ))) = _) ▸ hu'
    · have hv' := hv.mono (range_comp_subset_range
        (fun z : EuclideanSpace ℝ (Fin (m + (1 + ψ.dim))) × OpenCone ψ.link.carrier =>
          ψ.coneChart (EuclideanSpace ℝ (Fin m)) (e z.1, z.2)) fun x => ((f x).1, height (f x).2))
      refine e.symm.contDiff.comp_contDiffOn (hv'.fst.prodMk (ContDiffOn.prodMk
        ((hv'.snd.mul contDiffOn_const).log ?_) contDiffOn_const))
      rintro _ ⟨x, rfl⟩
      exact ((Real.exp_pos _).trans_eq (hvk (e x.1, x.2)).symm).ne'
    · refine (congrArg e.symm (Prod.ext ?_ (Prod.ext ?_ (hs _).symm))).trans
        (e.symm_apply_apply x.1)
      · exact (congrArg Prod.fst (hvq (e x.1, x.2)) :)
      · exact (congrArg Real.log (hvk (e x.1, x.2))).trans (Real.log_exp _)
  · exact .of_sides isOpen_univ (image_univ ▸ hu) (fun x _ => huf x) (fun p _ => (hapex _).2 rfl) k
  · refine .of_sides hf.isOpen_range (hv.mono (range_comp (Prod.map id height) f).ge) ?_
      (fun p hp => ?_) k
    · rintro _ ⟨x, rfl⟩
      exact (hvf x).trans (congrArg (Prod.map id height) (hg x).symm)
    · obtain ⟨x, hx⟩ := hp
      rw [← hx, hg x]
      exact (hapex x).1 (congrArg Prod.snd hx)

end Topology
