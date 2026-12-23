/-
A separating annulus splits the surface group as an amalgam along the product of commutators.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Surface.FiniteOrderSimple.BoundaryFree
import Canon.Lemmas.Surface.FiniteOrderSimple.Separating
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSides
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.FiniteOrderSimple.RelatorSum

/-!
# Separating curves in standard form

The core of an annulus in a closed connected oriented surface, if its complement is not connected
and it is not null-homotopic, is in suitable standard generators the product of the first `h`
of the `h + k` commutators, `h` and `k` positive: by van Kampen's theorem the group of the surface is the amalgam
of the free groups of the two sides, in each of which the core is the surface relator.

## Main results

* `Surface.FiniteOrderSimple.existsUnique_monoidHom_sides`
* `Surface.FiniteOrderSimple.exists_separating_split`
-/

open Set Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

namespace FiniteOrderSimple

open FundamentalGroup

/-! ### The amalgam -/

/-- The inclusion of the generators of the first `h` handles. -/
def leftHandles (h k : ℕ) : FreeGroup (Fin h ⊕ Fin h) →* SurfaceGroup (h + k) :=
  (PresentedGroup.mk _).comp (FreeGroup.map (Sum.map (Fin.castAdd k) (Fin.castAdd k)))

/-- The inclusion of the generators of the last `k` handles. -/
def rightHandles (h k : ℕ) : FreeGroup (Fin k ⊕ Fin k) →* SurfaceGroup (h + k) :=
  (PresentedGroup.mk _).comp (FreeGroup.map (Sum.map (Fin.natAdd h) (Fin.natAdd h)))

/-- The relator of the first `h` handles is the standard separating word. -/
theorem leftHandles_surfaceRelator (h k : ℕ) :
    leftHandles h k (surfaceRelator h) = sepWord (Nat.le_add_right h k) := by
  simp only [surfaceRelator, map_list_prod, List.map_ofFn, sepWord]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp only [leftHandles, handleComm, Function.comp_apply, MonoidHom.coe_comp, map_mul, map_inv,
    FreeGroup.map.of, Sum.map_inl, Sum.map_inr, PresentedGroup.of]
  rfl

/-- The relators of the two blocks of handles are inverse to each other. -/
theorem leftHandles_mul_rightHandles (h k : ℕ) :
    leftHandles h k (surfaceRelator h) * rightHandles h k (surfaceRelator k) = 1 := by
  rw [leftHandles, rightHandles, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul,
    ← surfaceRelator_add]
  exact PresentedGroup.one_of_mem rfl

/-- A group that is the amalgam of two free groups along their relators, the second inverted, is
the surface group, the common element being the standard separating word. -/
theorem exists_mulEquiv_of_amalgam {Γ : Type} [Group Γ] {h k : ℕ}
    (jA : FreeGroup (Fin h ⊕ Fin h) →* Γ) (jB : FreeGroup (Fin k ⊕ Fin k) →* Γ) (x : Γ)
    (hA : jA (surfaceRelator h) = x) (hB : jB (surfaceRelator k) = x⁻¹)
    (huniv : ∀ (H : Type) [Group H] (f : FreeGroup (Fin h ⊕ Fin h) →* H)
      (f' : FreeGroup (Fin k ⊕ Fin k) →* H),
      f (surfaceRelator h) * f' (surfaceRelator k) = 1 →
      ∃! Ψ : Γ →* H, Ψ.comp jA = f ∧ Ψ.comp jB = f') :
    ∃ e : Γ ≃* SurfaceGroup (h + k), e x = sepWord (Nat.le_add_right h k) := by
  let v : Fin (h + k) ⊕ Fin (h + k) → Γ := Sum.elim
    (Fin.addCases (fun i => jA (.of (.inl i))) fun i => jB (.of (.inl i)))
    (Fin.addCases (fun i => jA (.of (.inr i))) fun i => jB (.of (.inr i)))
  have hvA : (FreeGroup.lift v).comp (FreeGroup.map (Sum.map (Fin.castAdd k) (Fin.castAdd k))) =
      jA := by
    ext (i | i) <;> simp [v]
  have hvB : (FreeGroup.lift v).comp (FreeGroup.map (Sum.map (Fin.natAdd h) (Fin.natAdd h))) =
      jB := by
    ext (i | i) <;> simp [v]
  have hrel : ∀ r ∈ ({surfaceRelator (h + k)} : Set (FreeGroup _)), FreeGroup.lift v r = 1 := by
    rintro r rfl
    rw [surfaceRelator_add, map_mul, ← MonoidHom.comp_apply, hvA, ← MonoidHom.comp_apply, hvB, hA, hB,
      mul_inv_cancel]
  let Θ : SurfaceGroup (h + k) →* Γ := PresentedGroup.toGroup hrel
  have hΘ : Θ.comp (PresentedGroup.mk _) = FreeGroup.lift v := by
    ext i
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    exact PresentedGroup.toGroup.of hrel
  have hΘA : Θ.comp (leftHandles h k) = jA := by
    rw [leftHandles, ← MonoidHom.comp_assoc, hΘ, hvA]
  have hΘB : Θ.comp (rightHandles h k) = jB := by
    rw [rightHandles, ← MonoidHom.comp_assoc, hΘ, hvB]
  obtain ⟨Ψ, ⟨hΨA, hΨB⟩, -⟩ := huniv _ (leftHandles h k) (rightHandles h k)
    (leftHandles_mul_rightHandles h k)
  have h1 : Θ.comp Ψ = MonoidHom.id Γ :=
    (huniv Γ jA jB (by rw [hA, hB, mul_inv_cancel])).unique
      ⟨by rw [MonoidHom.comp_assoc, hΨA, hΘA], by rw [MonoidHom.comp_assoc, hΨB, hΘB]⟩
      ⟨MonoidHom.id_comp _, MonoidHom.id_comp _⟩
  have h2 : Ψ.comp Θ = MonoidHom.id _ := by
    have hA' : ∀ a, Ψ (jA a) = leftHandles h k a := DFunLike.congr_fun hΨA
    have hB' : ∀ a, Ψ (jB a) = rightHandles h k a := DFunLike.congr_fun hΨB
    refine PresentedGroup.ext fun i => ?_
    show Ψ (Θ (PresentedGroup.of i)) = PresentedGroup.of i
    rw [show Θ (PresentedGroup.of i) = v i from PresentedGroup.toGroup.of hrel]
    rcases i with i | i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [v, hA', hB', leftHandles, rightHandles, PresentedGroup.of]
  refine ⟨MonoidHom.toMulEquiv Ψ Θ h1 h2, ?_⟩
  show Ψ x = _
  rw [← hA, show Ψ (jA (surfaceRelator h)) = leftHandles h k (surfaceRelator h) from
    DFunLike.congr_fun hΨA _, leftHandles_surfaceRelator]

/-! ### Van Kampen's theorem for the two sides -/

variable {M : Type} [TopologicalSpace M] [LocallyPathConnectedSpace M]

omit [LocallyPathConnectedSpace M] in
/-- A side of an annulus is a deformation retract of its union with the annulus. -/
theorem bijective_mapOfEq_side {U : Set M} (hU : IsOpen U) (φ : ↥U ≃ₜ Circle × ℝ) {A B : Set M}
    (hB : IsClosed B) (hcov : A ∪ B = univ) (w : ℝ) (hw : w ≠ 0)
    (hAU : ∀ u : ↥U, (u : M) ∈ A ↔ w * (φ u).2 ≤ 0)
    (hAB : A ∩ B ⊆ U) (a : ↥A) :
    Function.Bijective (mapOfEq (ContinuousMap.inclusion (subset_union_left : A ⊆ A ∪ U))
      (rfl : ContinuousMap.inclusion subset_union_left a = _)) := by
  classical
  -- push the other half of the annulus to the core
  let G : I → Circle × ℝ → Circle × ℝ := fun s q =>
    if w * q.2 ≤ 0 then q else (q.1, (1 - (s : ℝ)) * q.2)
  have hG : Continuous fun p : I × (Circle × ℝ) => G p.1 p.2 := by
    refine continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop)
      fun p hp => ?_
    have : p.2.2 = 0 := (mul_eq_zero.1 hp).resolve_left hw
    exact Prod.ext rfl (by simp [this])
  let D : I × ↥(A ∪ U) → ↥(A ∪ U) := fun p =>
    if h : (p.2 : M) ∈ U then ⟨φ.symm (G p.1 (φ ⟨p.2, h⟩)), Or.inr (Subtype.coe_prop _)⟩ else p.2
  have hfix : ∀ (s : I) (x : ↥(A ∪ U)), (x : M) ∈ A → D (s, x) = x := by
    intro s x hx
    by_cases h : (x : M) ∈ U
    · refine Subtype.ext ?_
      simp [D, dif_pos h, G, if_pos ((hAU ⟨x, h⟩).1 hx)]
    · simp [D, h]
  have hDc : Continuous D := by
    rw [IsInducing.subtypeVal.continuous_iff]
    refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
    by_cases h : (x : M) ∈ U
    · refine ContinuousOn.continuousAt (s := {p : I × ↥(A ∪ U) | (p.2 : M) ∈ U}) ?_
        ((hU.preimage (f := fun p : I × ↥(A ∪ U) => (p.2 : M)) (by fun_prop)).mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun p : {p : I × ↥(A ∪ U) | (p.2 : M) ∈ U} =>
          ((φ.symm (G p.1.1 (φ ⟨p.1.2, p.2⟩)) : ↥U) : M) := by
        exact continuous_subtype_val.comp (φ.symm.continuous.comp (hG.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (φ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)))))
      exact this.congr fun p => by simp [D, dif_pos (show (p.1.2 : M) ∈ U from p.2)]
    · have hxA : (x : M) ∈ A := x.2.resolve_right h
      have hxB : (x : M) ∉ B := fun hx => h (hAB ⟨hxA, hx⟩)
      refine (continuous_snd.subtype_val.continuousAt (x := (s, x))).congr ?_
      filter_upwards [(hB.isOpen_compl.preimage (f := fun p : I × ↥(A ∪ U) => (p.2 : M))
        (by fun_prop)).mem_nhds hxB] with p hp
      have hpA : (p.2 : M) ∈ A := ((eq_univ_iff_forall.1 hcov) _).resolve_right hp
      simp [hfix p.1 p.2 hpA]
  have hend : ∀ x, (D (1, x) : M) ∈ A := by
    intro x
    by_cases h : (x : M) ∈ U
    · simp only [D, dif_pos h, G]
      split_ifs with hq
      · simpa using (hAU ⟨x, h⟩).2 hq
      · refine (hAU _).2 ?_
        simp
    · simpa [D, h] using x.2.resolve_right h
  let r : C(↥(A ∪ U), ↥A) := ⟨fun x => ⟨_, hend x⟩, by fun_prop⟩
  refine bijective_mapOfEq_of_homotopicRel _ r _ (Subtype.ext ?_) ?_ ?_
  · show (D (1, ContinuousMap.inclusion _ a) : M) = a
    rw [hfix _ _ a.2]
    rfl
  · convert ContinuousMap.HomotopicRel.refl (S := {a}) (ContinuousMap.id _) using 1
    ext1 y
    refine Subtype.ext ?_
    show (D (1, ContinuousMap.inclusion _ y) : M) = y
    rw [hfix _ _ y.2]
    rfl
  · refine ContinuousMap.HomotopicRel.symm ⟨?_⟩
    exact
      { toFun := D
        continuous_toFun := hDc
        map_zero_left := fun y => by
          by_cases h : (y : M) ∈ U
          · refine Subtype.ext ?_
            simp [D, dif_pos h, G]
          · simp [D, h]
        map_one_left := fun y => rfl
        prop' := fun s y hy => by
          obtain rfl : y = ContinuousMap.inclusion subset_union_left a := hy
          exact hfix s _ a.2 }

/-- Van Kampen's theorem for the two sides of an annulus: homomorphisms of the groups of the two
sides that agree on the core extend uniquely to the group of the surface. -/
theorem existsUnique_monoidHom_sides {U : Set M} (hU : IsOpen U) (φ : ↥U ≃ₜ Circle × ℝ)
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B) (hAc : IsConnected A) (hBc : IsConnected B)
    (hcov : A ∪ B = univ) (hAB : A ∩ B ⊆ U) (hAU : ∀ u : ↥U, (u : M) ∈ A ↔ (φ u).2 ≤ 0)
    (hBU : ∀ u : ↥U, (u : M) ∈ B ↔ 0 ≤ (φ u).2) {γA : C(Circle, ↥A)} {γB : C(Circle, ↥B)}
    (hγA : ∀ z, (γA z : M) = φ.symm (z, 0)) {b : M} (hγA1 : (γA 1 : M) = b)
    (hγB1 : (γB 1 : M) = b) (hγ : ∀ z, (γA z : M) = γB z)
    {H : Type} [Group H] (f : FundamentalGroup ↥A (γA 1) →* H)
    (f' : FundamentalGroup ↥B (γB 1) →* H) (hf : f (circleClass γA) = f' (circleClass γB)) :
    ∃! Ψ : FundamentalGroup M b →* H,
      Ψ.comp (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hγA1) = f ∧
        Ψ.comp (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hγB1) = f' := by
  subst hγA1
  -- the open pieces
  set b : M := (γA 1 : M)
  have hbU : b ∈ U := by simp [b, hγA]
  have hopen : ∀ {A B : Set M}, IsClosed B → A ∪ B = univ → A ∩ B ⊆ U → IsOpen (A ∪ U) := by
    intro A B hB hcov hAB
    have : A ∪ U = Bᶜ ∪ U := by
      ext x
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_cases hx : x ∈ B
        · exact Or.inr (h.elim (fun h => hAB ⟨h, hx⟩) id)
        · exact Or.inl hx
      · exact h.imp (fun h => ((eq_univ_iff_forall.1 hcov) x).resolve_right h) id
    rw [this]
    exact hB.isOpen_compl.union hU
  have hVA : IsOpen (A ∪ U) := hopen hB hcov hAB
  have hVB : IsOpen (B ∪ U) := hopen hA (by rwa [union_comm]) (by rwa [inter_comm])
  have hUc : IsConnected U := by
    have : ConnectedSpace ↥U := φ.symm.surjective.connectedSpace φ.symm.continuous
    exact isConnected_iff_connectedSpace.2 this
  have hinter : (A ∪ U) ∩ (B ∪ U) = U := by
    rw [← inter_union_distrib_right]
    exact union_eq_right.2 hAB
  have hpA : IsPathConnected (A ∪ U) := hVA.isConnected_iff_isPathConnected.1
    (hAc.union ⟨b, by exact ⟨(γA 1).2, hbU⟩⟩ hUc)
  have hpB : IsPathConnected (B ∪ U) := hVB.isConnected_iff_isPathConnected.1
    (hBc.union ⟨b, by exact ⟨hγB1 ▸ (γB 1).2, hbU⟩⟩ hUc)
  have hpU : IsPathConnected ((A ∪ U) ∩ (B ∪ U)) := by
    rw [hinter]
    exact hU.isConnected_iff_isPathConnected.1 hUc
  let bA : ↥(A ∪ U) := ⟨b, Or.inr hbU⟩
  let bB : ↥(B ∪ U) := ⟨b, Or.inr hbU⟩
  let iA : FundamentalGroup ↥A (γA 1) →* FundamentalGroup ↥(A ∪ U) bA :=
    mapOfEq (ContinuousMap.inclusion subset_union_left) rfl
  let iB : FundamentalGroup ↥B (γB 1) →* FundamentalGroup ↥(B ∪ U) bB :=
    mapOfEq (ContinuousMap.inclusion subset_union_left) (Subtype.ext hγB1)
  have hiA : Function.Bijective iA := bijective_mapOfEq_side hU φ hB hcov 1 one_ne_zero
    (fun u => by rw [one_mul]; exact hAU u) hAB (γA 1)
  have hiB : Function.Bijective iB := by
    have h := bijective_mapOfEq_side hU φ hA (by rwa [union_comm]) (-1) (by norm_num)
      (fun u => by rw [hBU u]; constructor <;> intro h <;> linarith)
      (by rwa [inter_comm]) (γB 1)
    suffices ∀ (y : ↥(B ∪ U)) (hy : ContinuousMap.inclusion subset_union_left (γB 1) = y),
        Function.Bijective (mapOfEq (ContinuousMap.inclusion subset_union_left) hy) from
      this _ _
    rintro _ rfl
    exact h
  -- the core
  let c : C(Circle, ↥((A ∪ U) ∩ (B ∪ U))) :=
    ⟨fun z => ⟨γA z, Or.inl (γA z).2, Or.inl (hγ z ▸ (γB z).2)⟩, by fun_prop⟩
  let eA := MulEquiv.ofBijective iA hiA
  let eB := MulEquiv.ofBijective iB hiB
  have hc : ∀ β : FundamentalGroup ↥((A ∪ U) ∩ (B ∪ U)) (c 1),
      ∃ n : ℤ, circleClass c ^ n = β := by
    let p : C(↥((A ∪ U) ∩ (B ∪ U)), Circle) :=
      ⟨fun x => (φ ⟨x, hinter.subset x.2⟩).1, by fun_prop⟩
    have hpc : ∀ z, p (c z) = z := fun z => by
      show (φ ⟨γA z, _⟩).1 = z
      simp [hγA]
    have hcp : (c.comp p).HomotopicRel (ContinuousMap.id _) {c 1} := by
      have hm : ∀ q : I × ↥((A ∪ U) ∩ (B ∪ U)),
          (φ.symm ((φ ⟨q.2, hinter.subset q.2.2⟩).1,
            (q.1 : ℝ) * (φ ⟨q.2, hinter.subset q.2.2⟩).2) : M) ∈ (A ∪ U) ∩ (B ∪ U) := fun q =>
        hinter.symm.subset (Subtype.coe_prop _)
      exact ⟨{ toFun := fun q => ⟨_, hm q⟩
               continuous_toFun := by fun_prop
               map_zero_left := fun x => Subtype.ext (by simp [c, p, hγA])
               map_one_left := fun x => Subtype.ext (by simp)
               prop' := fun s x hx => by
                 obtain rfl : x = c 1 := hx
                 exact Subtype.ext (by simp [c, p, hγA]) }⟩
    have hb : Function.Bijective (mapOfEq c (rfl : c 1 = c 1)) := by
      refine bijective_mapOfEq_of_homotopicRel c p rfl (hpc 1) ?_ hcp
      convert ContinuousMap.HomotopicRel.refl (S := {(1 : Circle)}) (ContinuousMap.id _) using 1
      exact ContinuousMap.ext hpc
    intro β
    obtain ⟨α, rfl⟩ := hb.2 β
    let g₁ : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, g₁ ^ n = α := by
      refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1 α),
        (Circle.fundamentalGroupEquiv 1).injective ?_⟩
      rw [map_zpow, Circle.fundamentalGroupEquiv_circleClass_id, ← ofAdd_zsmul]
      simp
    refine ⟨n, ?_⟩
    rw [map_zpow, mapOfEq_rfl_apply]
    rfl
  have hagree : ∀ β : FundamentalGroup ↥((A ∪ U) ∩ (B ∪ U)) ⟨b, Or.inr hbU, Or.inr hbU⟩,
      (f.comp eA.symm.toMonoidHom) (FundamentalGroup.map
          (ContinuousMap.inclusion inter_subset_left) _ β) =
        (f'.comp eB.symm.toMonoidHom) (FundamentalGroup.map
          (ContinuousMap.inclusion inter_subset_right) _ β) := by
    let F₁ : FundamentalGroup ↥((A ∪ U) ∩ (B ∪ U)) (c 1) →* H :=
      (f.comp eA.symm.toMonoidHom).comp
        (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) (c 1))
    let F₂ : FundamentalGroup ↥((A ∪ U) ∩ (B ∪ U)) (c 1) →* H :=
      (f'.comp eB.symm.toMonoidHom).comp
        (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) (c 1))
    suffices h0 : F₁ (circleClass c) = F₂ (circleClass c) by
      have : ∀ β, F₁ β = F₂ β := fun β => by
        obtain ⟨n, rfl⟩ := hc β
        rw [map_zpow, map_zpow, h0]
      exact this
    have h1 : eA (circleClass γA) = FundamentalGroup.map
        (ContinuousMap.inclusion inter_subset_left) _ (circleClass c) := by
      simp only [eA, MulEquiv.ofBijective_apply]
      exact (mapOfEq_rfl_apply _ _).trans rfl
    have h2 : eB (circleClass γB) = FundamentalGroup.map
        (ContinuousMap.inclusion inter_subset_right) _ (circleClass c) := by
      simp only [eB, iB, MulEquiv.ofBijective_apply, mapOfEq_apply]
      exact congrArg fromPath (congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => Subtype.ext (hγ _).symm)))
    show f (eA.symm _) = f' (eB.symm _)
    exact (congrArg f ((congrArg eA.symm h1).symm.trans (eA.symm_apply_apply _))).trans
      (hf.trans (congrArg f' ((congrArg eB.symm h2).symm.trans (eB.symm_apply_apply _))).symm)
  obtain ⟨Ψ, ⟨hΨA, hΨB⟩, huniq⟩ := existsUnique_monoidHom_of_isOpen_union hVA hVB
    (eq_univ_of_forall fun x => ((eq_univ_iff_forall.1 hcov) x).imp Or.inl Or.inl) hpA hpB hpU
    (Or.inr hbU) (Or.inr hbU) _ _ hagree
  have hfacA : ∀ α, mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ (rfl : (γA 1 : M) = b) α =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(A ∪ U), M)) bA (iA α) := by
    intro α
    rw [← mapOfEq_rfl_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(A ∪ U), M))]
    exact (DFunLike.congr_fun (mapOfEq_comp (y := bA)
      (ContinuousMap.inclusion (subset_union_left : A ⊆ A ∪ U))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(A ∪ U), M)) rfl rfl
      rfl) α).symm
  have hfacB : ∀ α, mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hγB1 α =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(B ∪ U), M)) bB (iB α) := by
    intro α
    rw [← mapOfEq_rfl_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(B ∪ U), M))]
    exact (DFunLike.congr_fun (mapOfEq_comp (y := bB)
      (ContinuousMap.inclusion (subset_union_left : B ⊆ B ∪ U))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(B ∪ U), M)) (Subtype.ext hγB1) rfl
      hγB1) α).symm
  refine ⟨Ψ, ⟨MonoidHom.ext fun α => ?_, MonoidHom.ext fun α => ?_⟩, fun Ψ' h => huniq Ψ' ?_⟩
  · rw [MonoidHom.comp_apply, hfacA]
    exact (DFunLike.congr_fun hΨA (iA α)).trans (congrArg f (eA.symm_apply_apply α))
  · rw [MonoidHom.comp_apply, hfacB]
    exact (DFunLike.congr_fun hΨB (iB α)).trans (congrArg f' (eB.symm_apply_apply α))
  · constructor <;> refine MonoidHom.ext fun α => ?_
    · obtain ⟨α, rfl⟩ := hiA.2 α
      rw [MonoidHom.comp_apply, ← hfacA]
      exact (DFunLike.congr_fun h.1 α).trans (congrArg f (eA.symm_apply_apply α)).symm
    · obtain ⟨α, rfl⟩ := hiB.2 α
      rw [MonoidHom.comp_apply, ← hfacB]
      exact (DFunLike.congr_fun h.2 α).trans (congrArg f' (eB.symm_apply_apply α)).symm

/-! ### The standard form -/

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M]

omit [LocallyPathConnectedSpace M] in
/-- **Separating curves in standard form.**  In a closed connected oriented surface, a nontrivial
element running around the core of an annulus whose complement is not connected is, in some
standard presentation, the product of the first `h` of the `h + k` commutators, `0 < h`, `0 < k`. -/
theorem exists_separating_split (o : Manifold.Orientation (𝓡∂ 2) M) {x₀ : M}
    {U : TopologicalSpace.Opens M}
    (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U) (hsep : ¬ IsPreconnected (core Ψ)ᶜ)
    {γ : C(Circle, M)} (hγ : ∀ z, γ z = annulusMap Ψ (z, 0))
    {x : FundamentalGroup M x₀} (hx : RepresentsLoop x γ) (hx1 : x ≠ 1) :
    ∃ (h k : ℕ) (e : FundamentalGroup M x₀ ≃* SurfaceGroup (h + k)),
      0 < h ∧ 0 < k ∧ IsOfType M (h + k) 0 0 ∧ e x = sepWord (Nat.le_add_right h k) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) M
  obtain ⟨h, k, A, B, hAcl, hBcl, hcov, hAB, hAU, hBU, hA, hB, hpA, hpB, htype⟩ :=
    exists_sides Ψ o hsep
  have hcore : ∀ z, γ z ∈ core Ψ := fun z => ⟨(z, 0), rfl, (hγ z).symm⟩
  have hgA : ∀ z, γ z ∈ A := fun z => (hAB.symm.subset (hcore z)).1
  have hgB : ∀ z, γ z ∈ B := fun z => (hAB.symm.subset (hcore z)).2
  let γA : C(Circle, ↥A) := ⟨fun z => ⟨γ z, hgA z⟩, by fun_prop⟩
  let γB : C(Circle, ↥B) := ⟨fun z => ⟨γ z, hgB z⟩, by fun_prop⟩
  have hγi : Function.Injective γ := fun z z' hz => by
    rw [hγ, hγ] at hz
    exact congrArg Prod.fst ((isOpenEmbedding_annulusMap Ψ).injective hz)
  obtain ⟨q, hq⟩ := hx
  set τ := FundamentalGroup.fundamentalGroupMulEquivOfPath q
  -- a disc on one side would make the core null-homotopic
  have hpos : ∀ {L : Set M} {g : ℕ}, IsOfType L g 1 0 → (∀ z, γ z ∈ L) → 0 < g := by
    intro L g hL hg
    by_contra h0
    obtain rfl : g = 0 := by omega
    refine hx1 (τ.injective (hq.trans ?_))
    exact Eq.trans (congrArg fromPath (Path.Homotopic.Quotient.eq.2
      (hL.homotopic_refl (circleLoop γ) fun t => hg _))) τ.map_one.symm
  have hside : ∀ {L : Set M} {g : ℕ}, IsOfType L g 1 0 →
      (∀ y : ↥L, (y : M) ∈ core Ψ → ¬ IsPlanarAt y) →
      ∀ γL : C(Circle, ↥L), (∀ z, (γL z : M) = γ z) → 0 < g →
      ∃ e : FundamentalGroup ↥L (γL 1) ≃* FreeGroup (Fin g ⊕ Fin g),
        e (circleClass γL) = surfaceRelator g := by
    intro L g hL hp γL hγL hg
    obtain ⟨e, y, hy, hey⟩ := exists_mulEquiv_boundary hg hL γL
      (fun z z' hz => hγi (by rw [← hγL, ← hγL, hz]))
      (fun z => hp _ ((hγL z).symm ▸ hcore z)) (γL 1)
    obtain ⟨c, hc⟩ := isConj_iff.1 ((representsLoop_circleClass γL).isConj hy)
    exact ⟨(MulAut.conj c).trans e, by rw [MulEquiv.trans_apply, MulAut.conj_apply, hc, hey]⟩
  have hh := hpos hA hgA
  have hk := hpos hB hgB
  obtain ⟨eA, heA⟩ := hside hA hpA γA (fun z => rfl) hh
  obtain ⟨eB, heB⟩ := hside hB hpB γB (fun z => rfl) hk
  obtain ⟨r, hr⟩ := exists_mulEquiv_map_surfaceRelator_inv k
  let eB' := eB.trans r
  have heB' : eB' (circleClass γB) = (surfaceRelator k)⁻¹ := by
    rw [MulEquiv.trans_apply, heB, hr]
  let mA : FundamentalGroup ↥A (γA 1) →* FundamentalGroup M (γ 1) :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ rfl
  let mB : FundamentalGroup ↥B (γB 1) →* FundamentalGroup M (γ 1) :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ rfl
  have hmA : mA (circleClass γA) = circleClass γ := (mapOfEq_rfl_apply _ _).trans rfl
  have hmB : mB (circleClass γB) = circleClass γ := (mapOfEq_rfl_apply _ _).trans rfl
  obtain ⟨e, he⟩ := exists_mulEquiv_of_amalgam (mA.comp eA.symm.toMonoidHom)
    (mB.comp eB'.symm.toMonoidHom) (circleClass γ)
    (by rw [MonoidHom.comp_apply, ← hmA, ← heA]; simp)
    (by
      rw [MonoidHom.comp_apply, ← hmB, ← map_inv, show surfaceRelator k = eB' (circleClass γB)⁻¹ by
        rw [map_inv, heB', inv_inv]]
      simp)
    fun H _ f f' hff => by
      have hs := existsUnique_monoidHom_sides (U := (U : Set M)) U.2 Ψ.toHomeomorph.symm
        hAcl hBcl (isConnected_iff_connectedSpace.2 hA.connectedSpace)
        (isConnected_iff_connectedSpace.2 hB.connectedSpace) hcov
        (by rw [hAB]; rintro _ ⟨p, -, rfl⟩; exact Subtype.coe_prop _)
        (fun u => by simpa [annulusMap] using hAU (Ψ.symm u))
        (fun u => by simpa [annulusMap] using hBU (Ψ.symm u))
        (γA := γA) (γB := γB) (b := γ 1) (fun z => hγ z) rfl rfl (fun z => rfl)
        (f.comp eA.toMonoidHom) (f'.comp eB'.toMonoidHom) (by
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, heA, heB', map_inv]
          exact eq_inv_of_mul_eq_one_left hff)
      obtain ⟨Θ, ⟨h1, h2⟩, hu⟩ := hs
      refine ⟨Θ, ⟨?_, ?_⟩, fun Θ' h' => hu Θ' ⟨?_, ?_⟩⟩
      · rw [← MonoidHom.comp_assoc, h1]; ext a; simp
      · rw [← MonoidHom.comp_assoc, h2]; ext a; simp
      · rw [← h'.1]; ext a; simp [mA]
      · rw [← h'.2]; ext a; simp [mB]
  refine ⟨h, k, τ.trans e, hh, hk, htype, ?_⟩
  rw [MulEquiv.trans_apply, hq]
  exact he

end FiniteOrderSimple

end Surface
