/-
The values of the characters modulo 2 on a framed link.
-/
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Skein.Cores

/-!
# The values of the characters modulo 2 on a framed link

Let `M` be a connected Hausdorff manifold with base point `x`.  A homomorphism from `π₁(M, x)` to
`{1, -1}` has a value on every framed link: the product of its values on elements represented by
the core curves.  The values of all characters form the class modulo 2 of the framed link.

## Main definitions

* `Skein.FramedLink.characterValue x α L`: the value of the character `α` on the framed link `L`.
* `Skein.ModTwoClass M x`: the group of classes modulo 2.
* `Skein.FramedLink.modTwoClass x L`: the class modulo 2 of the framed link `L`.
-/

open scoped ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (M) in
/-- **The group of classes modulo 2** of the space `M` at the base point `x`: the image of
`π₁(M, x)` in the group of functions from the characters `π₁(M, x) →* {1, -1}` to `{1, -1}`, an
element `g` going to the function `α ↦ α g`.  It is `π₁(M, x)` divided by the subgroup generated
by the squares, the first homology group of `M` with coefficients in `𝔽₂` when `M` is
path-connected. -/
def ModTwoClass (x : M) : Subgroup ((FundamentalGroup M x →* ℤˣ) → ℤˣ) :=
  (MonoidHom.pi fun α : FundamentalGroup M x →* ℤˣ => α).range

namespace FramedLink

section Value

/-- A character modulo 2 is constant on conjugacy classes. -/
theorem character_conj {x : M} (α : FundamentalGroup M x →* ℤˣ) (a g : FundamentalGroup M x) :
    α (a * g * a⁻¹) = α g := by
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

/-- A character modulo 2 has the same value on an element and on its inverse. -/
theorem character_inv {x : M} (α : FundamentalGroup M x →* ℤˣ) (g : FundamentalGroup M x) :
    α g⁻¹ = α g := by
  rw [map_inv, Int.units_inv_eq_self]

variable [T2Space M] [ConnectedSpace M]

/-- **The value of a character modulo 2 on a framed link**: the product of the values of the
homomorphism `α : π₁(M, x) →* {1, -1}` on elements of the fundamental group represented by the
core curves of the link `L`.  It does not depend on the core curves and the representing
elements (`Skein.FramedLink.HasCores.characterValue_eq`). -/
def characterValue (x : M) (α : FundamentalGroup M x →* ℤˣ) (L : FramedLink I M) : ℤˣ :=
  haveI : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  Classical.choose (exists_linkClass_prod (I := I) x α (character_conj α) (character_inv α))
    (Quotient.mk (isotopySetoid I M) L)

/-- The value of a character on a framed link is the product of its values on elements
represented by the core curves, for every family of core curves and every choice of
representing elements. -/
theorem HasCores.characterValue_eq {L : FramedLink I M} {n : ℕ} {c : Fin n → C(Circle, M)}
    (hc : L.HasCores c) {x : M} {γ : Fin n → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) (α : FundamentalGroup M x →* ℤˣ) :
    L.characterValue x α = ∏ i, α (γ i) :=
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  Classical.choose_spec (exists_linkClass_prod (I := I) x α (character_conj α) (character_inv α))
    L n c γ hc hγ

/-- Isotopic framed links have the same value under every character modulo 2. -/
theorem characterValue_eq_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') (x : M)
    (α : FundamentalGroup M x →* ℤˣ) : L.characterValue x α = L'.characterValue x α := by
  unfold characterValue
  rw [show Quotient.mk (isotopySetoid I M) L = Quotient.mk (isotopySetoid I M) L' from
    Quotient.sound h]

omit [T2Space M] in
/-- A framed link has core curves with representing elements at any base point. -/
theorem exists_hasCores_forall_representsLoop (L : FramedLink I M) (x : M) :
    ∃ (n : ℕ) (c : Fin n → C(Circle, M)) (γ : Fin n → FundamentalGroup M x),
      L.HasCores c ∧ ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i) := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  obtain ⟨n, c, hc⟩ := exists_hasCores L
  choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x (c i)
  exact ⟨n, c, γ, hc, hγ⟩

/-- Every character modulo 2 has the value `1` on the empty link. -/
theorem characterValue_empty (x : M) (α : FundamentalGroup M x →* ℤˣ) :
    (∅ : FramedLink I M).characterValue x α = 1 := by
  rw [(hasCores_empty (fun i : Fin 0 => i.elim0)).characterValue_eq
    (γ := fun i : Fin 0 => i.elim0) (fun i => i.elim0) α]
  exact Finset.prod_empty

end Value

section Class

variable [T2Space M] [ConnectedSpace M]

/-- **The class modulo 2 of a framed link**: the element of the group of classes modulo 2 whose
value at a character `α : π₁(M, x) →* {1, -1}` is the value of `α` on the link, the product of
`α` over elements represented by the core curves.  It is the image of the product of such
elements, the class of the link in `H₁(M; 𝔽₂)`. -/
def modTwoClass (x : M) (L : FramedLink I M) : ModTwoClass M x :=
  ⟨fun α => L.characterValue x α, by
    obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop x
    refine ⟨(List.ofFn γ).prod, ?_⟩
    funext α
    rw [hc.characterValue_eq hγ α, MonoidHom.pi_apply, map_list_prod, List.map_ofFn,
      List.prod_ofFn]
    rfl⟩

/-- The class modulo 2 of a framed link, evaluated at a character. -/
@[simp]
theorem modTwoClass_apply (x : M) (L : FramedLink I M) (α : FundamentalGroup M x →* ℤˣ) :
    (L.modTwoClass x : (FundamentalGroup M x →* ℤˣ) → ℤˣ) α = L.characterValue x α :=
  rfl

/-- Two framed links have the same class modulo 2 exactly when every character modulo 2 has
the same value on both. -/
theorem modTwoClass_eq_iff {x : M} {L L' : FramedLink I M} :
    L.modTwoClass x = L'.modTwoClass x ↔
      ∀ α : FundamentalGroup M x →* ℤˣ, L.characterValue x α = L'.characterValue x α :=
  ⟨fun h α => congrFun (congrArg Subtype.val h) α, fun h => Subtype.ext (funext h)⟩

/-- The class modulo 2 of a framed link is `1` exactly when every character modulo 2 has the
value `1` on it: the link is null-homologous modulo 2. -/
theorem modTwoClass_eq_one_iff {x : M} {L : FramedLink I M} :
    L.modTwoClass x = 1 ↔ ∀ α : FundamentalGroup M x →* ℤˣ, L.characterValue x α = 1 :=
  ⟨fun h α => congrFun (congrArg Subtype.val h) α, fun h => Subtype.ext (funext h)⟩

/-- Isotopic framed links have the same class modulo 2. -/
theorem modTwoClass_eq_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') (x : M) :
    L.modTwoClass x = L'.modTwoClass x :=
  modTwoClass_eq_iff.2 fun α => characterValue_eq_of_isotopic h x α

/-- The empty link has the class `1`. -/
@[simp]
theorem modTwoClass_empty (x : M) : (∅ : FramedLink I M).modTwoClass x = 1 :=
  modTwoClass_eq_one_iff.2 fun α => characterValue_empty x α

end Class

end FramedLink

end Skein
