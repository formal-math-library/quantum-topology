import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CohomologyShift
import Canon.Other.Proofs.LinkHomology.Spectrum.MooreWedge
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Sigma

/-!
# Cohomology modulo two of disjoint unions and wedges

The classes of a disjoint union, and of a wedge of well-pointed spaces, are the families of
classes of the summands, and so are their non-zero second Steenrod squares.
-/

noncomputable section

open Set Topology

namespace Canon.ModTwoCochain

open Canon.LinkHomology

variable {ι : Type} {Y : ι → Type} [∀ a, TopologicalSpace (Y a)] {n m : ℕ}

/-- The inclusion of a summand. -/
def summand (Y : ι → Type) [∀ a, TopologicalSpace (Y a)] (a : ι) : C(Y a, Σ b, Y b) :=
  ContinuousMap.sigmaMk a

open Classical in
/-- The cochain on a disjoint union with given restrictions. -/
def glue (f : ∀ a, Cochain (Y a) n) : Cochain (Σ a, Y a) n :=
  fun σ => f σ.exists_lift_sigma.choose σ.exists_lift_sigma.choose_spec.choose

theorem pullback_glue (f : ∀ a, Cochain (Y a) n) (a : ι) :
    pullback (summand Y a) (glue f) = f a := by
  funext τ
  let σ : SingularSimplex (Σ b, Y b) n := (summand Y a).comp τ
  have h := σ.exists_lift_sigma.choose_spec.choose_spec
  have key : ∀ (b : ι) (g : SingularSimplex (Y b) n), σ = (ContinuousMap.sigmaMk b).comp g →
      f b g = f a τ := by
    intro b g hg
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (DFunLike.congr_fun hg (stdSimplex.vertex 0))
    exact congrArg (f a) (ContinuousMap.ext fun t =>
      (eq_of_heq (Sigma.mk.inj_iff.1 (DFunLike.congr_fun hg t)).2).symm)
  exact key _ _ h

/-- A cochain on a disjoint union is determined by its restrictions. -/
theorem ext_summand {f g : Cochain (Σ a, Y a) n}
    (h : ∀ a, pullback (summand Y a) f = pullback (summand Y a) g) : f = g := by
  funext σ
  obtain ⟨a, τ, rfl⟩ := σ.exists_lift_sigma
  exact congrFun (h a) τ

/-- The union of one subset of each summand. -/
def sigmaSet (W : ∀ a, Set (Y a)) : Set (Σ a, Y a) :=
  {z | z.2 ∈ W z.1}

variable {W : ∀ a, Set (Y a)}

theorem summand_mapsFamily (a : ι) : MapsFamily (summand Y a) {W a} {sigmaSet W} :=
  mapsFamily_singleton fun _ h => h

theorem isRelCochain_sigma {f : Cochain (Σ a, Y a) n} :
    IsRelCochain {sigmaSet W} f ↔ ∀ a, IsRelCochain {W a} (pullback (summand Y a) f) := by
  refine ⟨fun hf a => hf.pullback (summand_mapsFamily a), fun h σ hσ => ?_⟩
  obtain ⟨a, τ, rfl⟩ := σ.exists_lift_sigma
  exact h a τ (isSmall_singleton.2 (Set.range_subset_iff.2 fun t =>
    (isSmall_singleton.1 hσ) ⟨t, rfl⟩))

theorem isRelCocycle_sigma {f : Cochain (Σ a, Y a) n} :
    IsRelCocycle {sigmaSet W} f ↔ ∀ a, IsRelCocycle {W a} (pullback (summand Y a) f) := by
  refine ⟨fun hf a => hf.pullback (summand_mapsFamily a), fun h => ⟨isRelCochain_sigma.2
    fun a => (h a).1, ext_summand fun a => ?_⟩⟩
  rw [← coboundary_pullback, (h a).2]
  rfl

theorem isRelCoboundary_sigma {f : Cochain (Σ a, Y a) n} :
    IsRelCoboundary {sigmaSet W} f ↔ ∀ a, IsRelCoboundary {W a} (pullback (summand Y a) f) := by
  refine ⟨fun hf a => hf.pullback (summand_mapsFamily a), fun h => ?_⟩
  cases n with
  | zero => exact ext_summand fun a => (h a).trans rfl
  | succ n =>
    choose g hg hgf using h
    refine ⟨glue g, isRelCochain_sigma.2 fun a => by rw [pullback_glue]; exact hg a,
      ext_summand fun a => ?_⟩
    rw [← coboundary_pullback, pullback_glue, hgf]

open Classical in
/-- The classes of a disjoint union are the families of classes. -/
theorem isAcyclic_sigma : IsAcyclic {sigmaSet W} n ↔ ∀ a, IsAcyclic {W a} n := by
  refine ⟨fun h a f hf => ?_, fun h f hf => isRelCoboundary_sigma.2
    fun a => h a _ (isRelCocycle_sigma.1 hf a)⟩
  let g : ∀ b, Cochain (Y b) n := Function.update (fun _ => 0) a f
  have hg : ∀ b, IsRelCocycle {W b} (g b) := fun b => by
    by_cases hb : b = a
    · subst hb; simpa [g] using hf
    · rw [show g b = 0 from Function.update_of_ne hb ..]
      exact ⟨.zero, map_zero _⟩
  have := (isRelCoboundary_sigma.1 (h (glue g) (isRelCocycle_sigma.2 fun b => by
    rw [pullback_glue]; exact hg b))) a
  rwa [pullback_glue, show g a = f from Function.update_self ..] at this

open Classical in
/-- A disjoint union has a non-zero square just where a summand has one. -/
theorem hasSquare_sigma : HasSquare {sigmaSet W} m ↔ ∃ a, HasSquare {W a} m := by
  constructor
  · rintro ⟨f, hf, hne⟩
    by_contra hall
    refine hne (isRelCoboundary_sigma.2 fun a => ?_)
    by_contra ha
    exact hall ⟨a, _, isRelCocycle_sigma.1 hf a, ha⟩
  · rintro ⟨a, f, hf, hne⟩
    let g : ∀ b, Cochain (Y b) m := Function.update (fun _ => 0) a f
    have hg : ∀ b, IsRelCocycle {W b} (g b) := fun b => by
      by_cases hb : b = a
      · subst hb; simpa [g] using hf
      · rw [show g b = 0 from Function.update_of_ne hb ..]
        exact ⟨.zero, map_zero _⟩
    refine ⟨glue g, isRelCocycle_sigma.2 fun b => by rw [pullback_glue]; exact hg b,
      fun hnull => hne ?_⟩
    have := isRelCoboundary_sigma.1 hnull a
    rwa [show pullback (summand Y a) (square (glue g)) = square (pullback (summand Y a) (glue g))
      from rfl, pullback_glue, show g a = f from Function.update_self ..] at this

section Wedge

variable {X : ι → TopCat.{0}} {x₀ : ∀ a, X a}

/-- The quotient map of a wedge. -/
def wedgeProj (X : ι → TopCat.{0}) (x₀ : ∀ a, X a) :
    C((Σ a, X a) ⊕ PUnit.{1}, basedWedge X x₀) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

open Classical in
/-- The points of a wedge with the base points sent to the extra point. -/
def wedgeForm (X : ι → TopCat.{0}) (x₀ : ∀ a, X a) :
    (Σ a, X a) ⊕ PUnit.{1} → (Σ a, X a) ⊕ PUnit.{1}
  | .inl z => if z.2 = x₀ z.1 then .inr PUnit.unit else .inl z
  | .inr u => .inr u

theorem wedgeForm_eq {a b : (Σ a, X a) ⊕ PUnit.{1}}
    (h : wedgeProj X x₀ a = wedgeProj X x₀ b) : wedgeForm X x₀ a = wedgeForm X x₀ b :=
  congrArg (Quot.lift (wedgeForm X x₀) fun _ _ ⟨c, ha, hb⟩ => by
    subst ha hb
    exact if_pos rfl) h

theorem wedgeProj_eq_base_iff (z : Σ a, X a) :
    wedgeProj X x₀ (.inl z) = basedWedgeBase X x₀ ↔ z.2 = x₀ z.1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hne
    have := wedgeForm_eq (b := .inr PUnit.unit) h
    simp [wedgeForm, hne] at this
  · obtain ⟨a, x⟩ := z
    obtain rfl : x = x₀ a := h
    exact Quot.sound ⟨a, rfl, rfl⟩

/-- A wedge of well-pointed spaces is well-pointed; it has classes in a degree exactly when a
summand has, and a non-zero square exactly when a summand has one. -/
theorem wedge_cohomology (h : ∀ a, IsWellPointed (X a) (x₀ a)) :
    (∀ n, IsAcyclic ({{basedWedgeBase X x₀}} : Set (Set (basedWedge X x₀))) n ↔
      ∀ a, IsAcyclic ({{x₀ a}} : Set (Set (X a))) n) ∧
    (∀ m, HasSquare ({{basedWedgeBase X x₀}} : Set (Set (basedWedge X x₀))) m ↔
      ∃ a, HasSquare ({{x₀ a}} : Set (Set (X a))) m) ∧
    IsWellPointed (basedWedge X x₀) (basedWedgeBase X x₀) := by
  choose hclosed W H hW hxW hH0 hHx hHW hH1 using h
  let q := wedgeProj X x₀
  let U : Set ((Σ a, X a) ⊕ PUnit.{1}) := Sum.inl '' sigmaSet W ∪ Set.range Sum.inr
  have hWopen : IsOpen (sigmaSet W) := isOpen_sigma_iff.2 fun a => hW a
  have hK : q ⁻¹' {basedWedgeBase X x₀} =
      Sum.inl '' sigmaSet (fun a => {x₀ a}) ∪ Set.range Sum.inr := by
    ext (z | u)
    · simp [q, wedgeProj_eq_base_iff, sigmaSet]
    · exact iff_of_true rfl (Or.inr ⟨u, rfl⟩)
  let G : C(((Σ a, X a) ⊕ PUnit.{1}) × ℝ, (Σ a, X a) ⊕ PUnit.{1}) :=
    ⟨fun w => Sum.map (fun z => (⟨z.1, H z.1 (z.2, w.2)⟩ : Σ a, X a)) id w.1, by
      refine (Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff).2 ?_
      refine continuous_sum_dom.2 ⟨continuous_inl.comp ?_, continuous_inr.comp continuous_fst⟩
      refine (Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff).2 ?_
      exact continuous_sigma fun a => continuous_sigmaMk.comp (H a).continuous⟩
  have hres := collapse (q := q) isQuotientMap_quot_mk (U := U)
    ((isOpenMap_inl _ hWopen).union isOpen_range_inr)
    (by
      rw [hK]
      exact (IsClosedEmbedding.inl.isClosedMap (sigmaSet fun a => {x₀ a})
        (isClosed_sigma_iff.2 fun a => hclosed a)).union
        IsClosedEmbedding.inr.isClosed_range)
    (by
      rw [hK]
      refine Set.union_subset_union (Set.image_mono fun z hz => ?_) subset_rfl
      show z.2 ∈ W z.1
      rw [show z.2 = x₀ z.1 from hz]
      exact hxW z.1)
    (fun a b he hne => by
      have h' := wedgeForm_eq he
      have ha : ∀ c, q c ≠ basedWedgeBase X x₀ → wedgeForm X x₀ c = c := by
        rintro (z | u) hc
        · exact if_neg fun hz => hc ((wedgeProj_eq_base_iff z).2 hz)
        · rfl
      rwa [ha a hne, ha b (he ▸ hne)] at h')
    G (fun w => by
      rcases w with ⟨a, x⟩ | u
      · show Sum.inl (⟨a, H a (x, 0)⟩ : Σ a, X a) = Sum.inl ⟨a, x⟩
        rw [hH0]
      · rfl)
    (fun w t hw => by
      rcases w with ⟨a, x⟩ | u
      · obtain rfl : x = x₀ a := (wedgeProj_eq_base_iff _).1 hw
        exact (wedgeProj_eq_base_iff _).2 (hHx a t)
      · rfl)
    (by
      rintro ⟨w, t⟩ ⟨(⟨z, hz, rfl⟩ | ⟨u, rfl⟩), -⟩
      · exact Or.inl ⟨_, (hHW z.1 ⟨hz, trivial⟩ : H z.1 (z.2, t) ∈ W z.1), rfl⟩
      · exact Or.inr ⟨u, rfl⟩)
    (by
      rintro w (⟨z, hz, rfl⟩ | ⟨u, rfl⟩)
      · exact (wedgeProj_eq_base_iff _).2 (hH1 z.1 _ hz)
      · rfl)
  let R : Set ((Σ a, X a) ⊕ PUnit.{1}) := Set.range Sum.inl
  let e : (Σ a, X a) ≃ₜ R := IsEmbedding.inl.toHomeomorph
  have he : e ⁻¹' (Subtype.val ⁻¹' U) = sigmaSet W := by
    ext z
    show Sum.inl z ∈ U ↔ _
    simp [U]
  have hexc := (isClassIso_excision
    ((isOpenMap_inl _ hWopen).union isOpen_range_inr : IsOpen U)
    (isOpen_range_inl : IsOpen R) (Set.eq_univ_of_forall fun w => by
      rcases w with z | u
      · exact Or.inr ⟨z, rfl⟩
      · exact Or.inl (Or.inr ⟨u, rfl⟩))).isShift
  have h := hres.1.trans (hexc.symm.trans (isClassIso_homeomorph e he).isShift.symm)
  have hnear := fun a => (isClassIso_neighbourhood (hxW a) (H a) (hH0 a) (hHx a) (hHW a)
    (hH1 a)).isShift
  refine ⟨fun n => ?_, fun m => ?_, hres.2⟩
  · exact ((h.isAcyclic_iff n).trans isAcyclic_sigma).trans
      (forall_congr' fun a => ((hnear a).isAcyclic_iff n).symm)
  · exact ((h.hasSquare_iff m).trans hasSquare_sigma).trans
      (exists_congr fun a => ((hnear a).hasSquare_iff m).symm)

end Wedge

section Based

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- A cochain relative to a point is one that vanishes on the constant simplex there. -/
theorem isRelCochain_point {f : Cochain X n} :
    IsRelCochain {{x₀}} f ↔ f ∈ basedCochains X x₀ n := by
  refine ⟨fun h => h _ (isSmall_singleton.2 ?_), fun h σ hσ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    rfl
  · rw [isSmall_singleton] at hσ
    rw [show σ = ContinuousMap.const _ x₀ from ContinuousMap.ext fun t => hσ ⟨t, rfl⟩]
    exact h

theorem isRelCocycle_point {f : Cochain X n} :
    IsRelCocycle {{x₀}} f ↔ f ∈ modTwoCocycles X x₀ n :=
  and_congr isRelCochain_point LinearMap.mem_ker.symm

theorem isRelCoboundary_point {f : Cochain X n} :
    IsRelCoboundary {{x₀}} f ↔ f ∈ modTwoCoboundaries X x₀ n := by
  cases n with
  | zero => exact (Submodule.mem_bot _).symm
  | succ n => exact ⟨fun ⟨g, hg, h⟩ => ⟨g, isRelCochain_point.1 hg, h⟩,
      fun ⟨g, hg, h⟩ => ⟨g, isRelCochain_point.2 hg, h⟩⟩

/-- No classes means the reduced cohomology modulo two is trivial. -/
theorem isAcyclic_point_iff :
    IsAcyclic {{x₀}} n ↔ Subsingleton (reducedCohomologyModTwo X x₀ n) := by
  refine Iff.trans ?_ Submodule.Quotient.subsingleton_iff.symm
  refine ⟨fun h => eq_top_iff.2 fun f _ => isRelCoboundary_point.1 (h _ (isRelCocycle_point.2 f.2)),
    fun h f hf => isRelCoboundary_point.2 ?_⟩
  have := (eq_top_iff.1 h) (Submodule.mem_top (x := (⟨f, isRelCocycle_point.1 hf⟩ :
    modTwoCocycles X x₀ n)))
  exact this

theorem steenrodSqTwoNat_mk (f : modTwoCocycles X x₀ m) :
    steenrodSqTwoNat X x₀ m (Submodule.Quotient.mk f) = 0 ↔
      square f.1 ∈ modTwoCoboundaries X x₀ (m + 2) := by
  show (Submodule.Quotient.mk
      (⟨_, cupProductModTwo_self_mem_cocycles ((m : ℤ) - 2) (m + 2) f.2⟩ :
        modTwoCocycles X x₀ (m + 2)) :
      modTwoCocycles X x₀ (m + 2) ⧸
        (modTwoCoboundaries X x₀ (m + 2)).comap (modTwoCocycles X x₀ (m + 2)).subtype) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply, square,
    ← cupProductModTwo_eq_cupOmitting (i := (m : ℤ) - 2) (by push_cast; ring)]

/-- A non-zero second Steenrod square in a degree is a cocycle whose square is no coboundary. -/
theorem hasSquare_point_iff {b : ℤ} (h : b = (m : ℤ) + 2) :
    HasSquare {{x₀}} m ↔ steenrodSqTwo X x₀ h ≠ 0 := by
  subst h
  show HasSquare {{x₀}} m ↔ steenrodSqTwoNat X x₀ m ≠ 0
  constructor
  · rintro ⟨f, hf, hne⟩ h0
    exact hne (isRelCoboundary_point.2 ((steenrodSqTwoNat_mk ⟨f, isRelCocycle_point.1 hf⟩).1
      (by rw [h0]; rfl)))
  · intro hne
    by_contra hall
    refine hne (LinearMap.ext fun z => ?_)
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine (steenrodSqTwoNat_mk f).2 (isRelCoboundary_point.1 ?_)
    by_contra hnull
    exact hall ⟨_, isRelCocycle_point.2 f.2, hnull⟩

/-- The vertices of a path joining two points, as a one-simplex. -/
def joinSimplex {x y : X} (γ : Path x y) : SingularSimplex X 1 :=
  γ.toContinuousMap.comp ⟨fun t => ⟨t.1 1, stdSimplex.zero_le t 1, stdSimplex.le_one t 1⟩,
    Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _⟩

/-- A path-connected space has no classes in degree zero. -/
theorem isAcyclic_zero [PathConnectedSpace X] : IsAcyclic {{x₀}} 0 := by
  intro f hf
  refine funext fun σ => ?_
  let y := σ (stdSimplex.vertex 0)
  let γ : Path x₀ y := (PathConnectedSpace.joined x₀ y).somePath
  have hend : ∀ i : Fin 2, (joinSimplex γ).face i =
      ContinuousMap.const _ (if i = 0 then y else x₀) := fun i => by
    refine ContinuousMap.ext fun t => ?_
    obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
    fin_cases i <;>
      simp [SingularSimplex.face, joinSimplex, stdSimplex.map_vertex, stdSimplex.vertex, y]
  have h := congrFun hf.2 (joinSimplex γ)
  rw [modTwoCoboundary_apply, Fin.sum_univ_two, hend, hend, if_pos rfl,
    if_neg (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply] at h
  rw [show f (ContinuousMap.const _ x₀) = 0 from isRelCochain_point.1 hf.1, add_zero] at h
  rw [show σ = ContinuousMap.const _ y from ContinuousMap.ext fun t => by
    rw [Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) t (stdSimplex.vertex 0)]; rfl]
  exact h

end Based

end Canon.ModTwoCochain

end
