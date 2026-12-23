/-
Crystal bases along isomorphisms of modules.
-/
import Canon.Crystal.CrystalBasis
import Canon.Lemmas.Crystal.UqString
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Crystal bases are carried along isomorphisms of modules

An isomorphism `φ` of modules over a quantum group that commutes with Kashiwara's operators, as
every isomorphism of integrable modules does, carries the lattice of the monomials
`f̃_{i₁} ⋯ f̃_{iᵣ} v` and the set of their nonzero classes modulo `q` to those of `φ v`, and
crystal bases to crystal bases.

## Main results

* `StandardForms.CanonicalBasis.CrystalPresentation.map_list_prod_apply`: monomials.
* `StandardForms.CanonicalBasis.CrystalPresentation.map_span_range_monomial`: their lattices.
* `StandardForms.CanonicalBasis.CrystalPresentation.exists_classEquiv`: the induced bijection of
  the classes modulo `q`, and of the classes of monomials.
* `StandardForms.CanonicalBasis.CrystalPresentation.isCrystalBasis_of_linearEquiv`: crystal bases.
-/

namespace StandardForms.CanonicalBasis.CrystalPresentation

open scoped Pointwise
open QuantumGroup

section Linear

variable {V V' : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [AddCommGroup V']
  [Module (RatFunc ℚ) V'] (φ : V ≃ₗ[RatFunc ℚ] V')

/-- An intertwiner of two families of operators intertwines their monomials. -/
theorem map_list_prod_apply {ι : Type*} (f : ι → Module.End (RatFunc ℚ) V)
    (f' : ι → Module.End (RatFunc ℚ) V') (hf : ∀ i x, φ (f i x) = f' i (φ x)) (l : List ι)
    (x : V) : φ ((l.map f).prod x) = (l.map f').prod (φ x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
      Module.End.mul_apply, hf, ih]

/-- An intertwiner carries the lattice spanned by the monomials applied to a vector to the
lattice spanned by the monomials applied to its image. -/
theorem map_span_range_monomial {ι : Type*} (f : ι → Module.End (RatFunc ℚ) V)
    (f' : ι → Module.End (RatFunc ℚ) V') (hf : ∀ i x, φ (f i x) = f' i (φ x)) (v : V) :
    (Submodule.span Crystal.regularAtZero (Set.range fun l : List ι => (l.map f).prod v)).map
        (φ.toLinearMap.restrictScalars Crystal.regularAtZero) =
      Submodule.span Crystal.regularAtZero
        (Set.range fun l : List ι => (l.map f').prod (φ v)) := by
  rw [Submodule.map_span, ← Set.range_comp]
  exact congrArg _ (congrArg Set.range (funext fun l => map_list_prod_apply φ f f' hf l v))

/-- Membership in the image of a lattice. -/
theorem map_mem_iff_mem {L : Submodule Crystal.regularAtZero V}
    {L' : Submodule Crystal.regularAtZero V'}
    (hL : L.map (φ.toLinearMap.restrictScalars Crystal.regularAtZero) = L') (x : V) :
    φ x ∈ L' ↔ x ∈ L := by
  subst hL
  exact ⟨fun ⟨y, hy, hyx⟩ => φ.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- Membership in `q` times the image of a lattice. -/
theorem map_mem_smul_iff {L : Submodule Crystal.regularAtZero V}
    {L' : Submodule Crystal.regularAtZero V'}
    (hL : L.map (φ.toLinearMap.restrictScalars Crystal.regularAtZero) = L') (x : V) :
    φ x ∈ (RatFunc.X : RatFunc ℚ) • L' ↔ x ∈ (RatFunc.X : RatFunc ℚ) • L := by
  rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, hyx⟩
    refine ⟨φ.symm y, (map_mem_iff_mem φ hL _).mp (by rwa [φ.apply_symm_apply]), φ.injective ?_⟩
    rw [map_smul, φ.apply_symm_apply, hyx]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨φ y, (map_mem_iff_mem φ hL y).mpr hy, (map_smul φ _ y).symm⟩

/-- A linear isomorphism that carries `L` to `L'` induces a bijection of `L / q L` with
`L' / q L'`, linear over the functions regular at `0`, sending the class of `x` to the class of
`φ x`. -/
theorem exists_classEquiv {L : Submodule Crystal.regularAtZero V}
    {L' : Submodule Crystal.regularAtZero V'}
    (hL : L.map (φ.toLinearMap.restrictScalars Crystal.regularAtZero) = L') :
    ∃ π : (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) ≃ₗ[Crystal.regularAtZero]
        (↥L' ⧸ Submodule.comap L'.subtype ((RatFunc.X : RatFunc ℚ) • L')),
      ∀ (x : L) (y : L'), φ x = y → π (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  let e : ↥L ≃ₗ[Crystal.regularAtZero] ↥L' :=
    LinearEquiv.ofBijective
      ((φ.toLinearMap.restrictScalars Crystal.regularAtZero).restrict
        fun x hx => (map_mem_iff_mem φ hL x).mpr hx)
      ⟨fun a b h => Subtype.ext (φ.injective (congrArg Subtype.val h)), fun y =>
        ⟨⟨φ.symm y, (map_mem_iff_mem φ hL _).mp (by rw [φ.apply_symm_apply]; exact y.2)⟩,
          Subtype.ext (φ.apply_symm_apply _)⟩⟩
  have he : ∀ x : L, ((e x : L') : V') = φ x := fun _ => rfl
  refine ⟨Submodule.Quotient.equiv _ _ e ?_, fun x y hxy => ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (map_mem_smul_iff φ hL x).mpr hx
    · intro hy
      refine ⟨e.symm y, (map_mem_smul_iff φ hL _).mp ?_, e.apply_symm_apply y⟩
      show φ ((e.symm y : L) : V) ∈ _
      rw [← he, e.apply_symm_apply]
      exact hy
  · exact congrArg Submodule.Quotient.mk (Subtype.ext hxy : e x = y)

/-- The bijection of classes carries the nonzero classes of the monomials of `v` onto those of
the monomials of `φ v`. -/
theorem classEquiv_image_monomialClasses {ι : Type*} (f : ι → Module.End (RatFunc ℚ) V)
    (f' : ι → Module.End (RatFunc ℚ) V') (hf : ∀ i x, φ (f i x) = f' i (φ x)) (v : V)
    {L : Submodule Crystal.regularAtZero V} {L' : Submodule Crystal.regularAtZero V'}
    (hL : L.map (φ.toLinearMap.restrictScalars Crystal.regularAtZero) = L')
    (π : (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) ≃ₗ[Crystal.regularAtZero]
      (↥L' ⧸ Submodule.comap L'.subtype ((RatFunc.X : RatFunc ℚ) • L')))
    (hπ : ∀ (x : L) (y : L'), φ x = y → π (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) :
    π '' {b | b ≠ 0 ∧ ∃ l : List ι, ∃ x : L,
        (x : V) = (l.map f).prod v ∧ Submodule.Quotient.mk x = b} =
      {b | b ≠ 0 ∧ ∃ l : List ι, ∃ y : L',
        (y : V') = (l.map f').prod (φ v) ∧ Submodule.Quotient.mk y = b} := by
  ext b
  constructor
  · rintro ⟨_, ⟨hne, l, x, hx, rfl⟩, rfl⟩
    exact ⟨fun h => hne (π.injective (h.trans (map_zero π).symm)), l,
      ⟨φ x, (map_mem_iff_mem φ hL _).mpr x.2⟩,
      by rw [← map_list_prod_apply φ f f' hf, ← hx], (hπ x _ rfl).symm⟩
  · rintro ⟨hne, l, y, hy, rfl⟩
    let x : L := ⟨φ.symm y, (map_mem_iff_mem φ hL _).mp (by rw [φ.apply_symm_apply]; exact y.2)⟩
    have hxy : π (Submodule.Quotient.mk x) = Submodule.Quotient.mk y :=
      hπ x y (φ.apply_symm_apply _)
    refine ⟨Submodule.Quotient.mk x, ⟨fun h => hne ?_, l, x, φ.injective ?_, rfl⟩, hxy⟩
    · rw [← hxy, h, map_zero]
    · rw [map_list_prod_apply φ f f' hf, ← hy]
      exact φ.apply_symm_apply _

/-- A submodule carried by a linear isomorphism to the span of a basis over the functions regular
at `0` is itself the span of a basis. -/
theorem exists_basis_span_of_map {L : Submodule Crystal.regularAtZero V}
    {L' : Submodule Crystal.regularAtZero V'}
    (hL : L.map (φ.toLinearMap.restrictScalars Crystal.regularAtZero) = L')
    (h : ∃ S : Set V', LinearIndependent (RatFunc ℚ) (fun x : S => (x : V')) ∧
      Submodule.span (RatFunc ℚ) S = ⊤ ∧ L' = Submodule.span Crystal.regularAtZero S) :
    ∃ S : Set V, LinearIndependent (RatFunc ℚ) (fun x : S => (x : V)) ∧
      Submodule.span (RatFunc ℚ) S = ⊤ ∧ L = Submodule.span Crystal.regularAtZero S := by
  obtain ⟨S, hS, hspan, hLS⟩ := h
  refine ⟨φ.symm '' S, ?_, ?_, ?_⟩
  · have h1 : LinearIndependent (RatFunc ℚ) fun x : S => φ.symm (x : V') := by
      have h2 := hS.map' φ.symm.toLinearMap φ.symm.ker
      exact h2
    exact h1.linearIndepOn_id' (Set.image_eq_range _ _).symm
  · rw [← LinearEquiv.coe_coe, Submodule.span_image, hspan, Submodule.map_top, LinearEquiv.range]
  · ext x
    have himage : Submodule.span Crystal.regularAtZero (φ.symm '' S) =
        (Submodule.span Crystal.regularAtZero S).map
          (φ.symm.toLinearMap.restrictScalars Crystal.regularAtZero) := by
      rw [Submodule.map_span]
      rfl
    rw [himage, ← hLS]
    constructor
    · exact fun hx => ⟨φ x, (map_mem_iff_mem φ hL x).mpr hx, φ.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      refine (map_mem_iff_mem φ hL _).mp ?_
      rwa [LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, φ.apply_symm_apply]

end Linear

section Modules

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {V V' : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [Module ℚ V]
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) V]
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) V]
variable [AddCommGroup V'] [Module (RatFunc ℚ) V'] [Module ℚ V']
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) V']
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) V']

/-- **Crystal bases are carried along isomorphisms.**  If `φ` is an isomorphism of modules over
the quantum group commuting with Kashiwara's operators, `L` is carried to `L'` and `B` to `B'`,
and `(L', B')` is a crystal basis, then so is `(L, B)`. -/
theorem isCrystalBasis_of_linearEquiv
    (φ : V ≃ₗ[Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R] V')
    (he : ∀ i x, φ (Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V i x) =
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V' i (φ x))
    (hf : ∀ i x, φ (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V i x) =
      Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V' i (φ x))
    {L : Submodule Crystal.regularAtZero V} {L' : Submodule Crystal.regularAtZero V'}
    (hL : L.map ((φ.restrictScalars (RatFunc ℚ)).toLinearMap.restrictScalars
      Crystal.regularAtZero) = L')
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    {B' : Set (↥L' ⧸ Submodule.comap L'.subtype ((RatFunc.X : RatFunc ℚ) • L'))}
    (π : (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) ≃ₗ[Crystal.regularAtZero]
      (↥L' ⧸ Submodule.comap L'.subtype ((RatFunc.X : RatFunc ℚ) • L')))
    (hπ : ∀ (x : L) (y : L'), φ x = y → π (Submodule.Quotient.mk x) = Submodule.Quotient.mk y)
    (hB : π '' B = B') (h : IsCrystalBasis R V' L' B') : IsCrystalBasis R V L B := by
  set ψ : V ≃ₗ[RatFunc ℚ] V' := φ.restrictScalars (RatFunc ℚ) with hψdef
  have hmem : ∀ x, φ x ∈ L' ↔ x ∈ L := map_mem_iff_mem ψ hL
  have hmemB : ∀ b, π b ∈ B' ↔ b ∈ B := fun b => by
    rw [← hB]
    exact π.injective.mem_set_image
  let img : L → L' := fun x => ⟨φ x, (hmem x).mpr x.2⟩
  have himg : ∀ x : L, π (Submodule.Quotient.mk x) = Submodule.Quotient.mk (img x) :=
    fun x => hπ x _ rfl
  have hbij : Function.Bijective fun b : B => (⟨π b, (hmemB b).mpr b.2⟩ : B') :=
    ⟨fun a b hab => Subtype.ext (π.injective (congrArg Subtype.val hab)), fun b =>
      ⟨⟨π.symm b, (hmemB _).mp (by rw [π.apply_symm_apply]; exact b.2)⟩,
        Subtype.ext (π.apply_symm_apply _)⟩⟩
  let πQ : (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) →ₗ[ℚ]
      (↥L' ⧸ Submodule.comap L'.subtype ((RatFunc.X : RatFunc ℚ) • L')) :=
    (π.toLinearMap.toAddMonoidHom).toRatLinearMap
  have hse : ∀ i, ∀ x ∈ L,
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V i x ∈ L :=
    fun i x hx => (hmem _).mp (by rw [he]; exact h.stable_e i _ ((hmem x).mpr hx))
  have hsf : ∀ i, ∀ x ∈ L,
      Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V i x ∈ L :=
    fun i x hx => (hmem _).mp (by rw [hf]; exact h.stable_f i _ ((hmem x).mpr hx))
  have hqe : ∀ (i : I) (x : L), π (Submodule.Quotient.mk ⟨_, hse i x x.2⟩) =
      Submodule.Quotient.mk ⟨_, h.stable_e i _ (img x).2⟩ := fun i x => hπ _ _ (he i x)
  have hqf : ∀ (i : I) (x : L), π (Submodule.Quotient.mk ⟨_, hsf i x x.2⟩) =
      Submodule.Quotient.mk ⟨_, h.stable_f i _ (img x).2⟩ := fun i x => hπ _ _ (hf i x)
  refine
    { lattice := ?_
      basis_indep := ?_
      basis_span := ?_
      basis_mem := ?_
      weight_sum := ?_
      stable_e := hse
      stable_f := hsf
      e_basis := ?_
      f_basis := ?_
      f_eq_iff := ?_ }
  · exact exists_basis_span_of_map ψ hL h.lattice
  · have h1 : LinearIndependent ℚ (fun b : B => πQ b) := h.basis_indep.comp _ hbij.1
    exact LinearIndependent.of_comp πQ h1
  · have h1 : (Submodule.span ℚ B).map πQ = ⊤ := by
      rw [Submodule.map_span, show πQ '' B = B' from hB, h.basis_span]
    rw [eq_top_iff]
    intro b _
    obtain ⟨c, hc, hcb⟩ := h1.ge (Submodule.mem_top (x := πQ b))
    have hcb' : π c = π b := hcb
    rwa [π.injective hcb'] at hc
  · intro b hb
    obtain ⟨wt, y, hy, hyb⟩ := h.basis_mem (π b) ((hmemB b).mpr hb)
    have hx : φ.symm (y : V') ∈ L := (hmem _).mp (by rw [φ.apply_symm_apply]; exact y.2)
    refine ⟨wt, ⟨_, hx⟩, Uq.map_mem_weightSpace φ.symm.toLinearMap hy, π.injective ?_⟩
    exact (hπ _ y (φ.apply_symm_apply _)).trans hyb
  · refine le_antisymm ?_ (iSup_le fun wt => inf_le_left)
    intro x hx
    have h1 := (hmem x).mpr hx
    rw [h.weight_sum] at h1
    rw [← φ.symm_apply_apply x]
    refine Submodule.iSup_induction
      (fun wt => L' ⊓ (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V'
        wt).restrictScalars Crystal.regularAtZero)
      (motive := fun y => φ.symm y ∈ ⨆ wt, L ⊓ (weightSpace
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V
          wt).restrictScalars Crystal.regularAtZero)
      h1 ?_ ?_ ?_
    · rintro wt y ⟨hy, hyw⟩
      exact Submodule.mem_iSup_of_mem wt
        ⟨(hmem _).mp (by rwa [φ.apply_symm_apply]),
          Uq.map_mem_weightSpace φ.symm.toLinearMap hyw⟩
    · rw [map_zero]
      exact zero_mem _
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb
  · intro i x hx
    rcases h.e_basis i (img x) (himg x ▸ (hmemB _).mpr hx) with h1 | h1
    · exact Or.inl ((hmemB _).mp (hqe i x ▸ h1))
    · exact Or.inr (π.injective ((hqe i x).trans (h1.trans (map_zero π).symm)))
  · intro i x hx
    rcases h.f_basis i (img x) (himg x ▸ (hmemB _).mpr hx) with h1 | h1
    · exact Or.inl ((hmemB _).mp (hqf i x ▸ h1))
    · exact Or.inr (π.injective ((hqf i x).trans (h1.trans (map_zero π).symm)))
  · intro i x y hx hy
    have h1 := h.f_eq_iff i (img x) (img y) (himg x ▸ (hmemB _).mpr hx)
      (himg y ▸ (hmemB _).mpr hy)
    rw [← hqf i x, ← hqe i y, ← himg x, ← himg y] at h1
    exact (π.injective.eq_iff.symm.trans (h1.trans π.injective.eq_iff))

end Modules

end StandardForms.CanonicalBasis.CrystalPresentation
