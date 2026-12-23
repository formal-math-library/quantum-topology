/-
A separating circle splits the free group of a surface with one boundary circle.
-/
import Canon.Lemmas.StableMappingClass.SeparatingCurve.BorderPiece
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSplit

/-!
# The free group cut along a separating circle

If a surface is the union of a piece of type `(h, 1, 0)` and a piece of type `(k, 2, 0)` along a
circle with a bicollar, then by van Kampen's theorem its group at a point of the circle has a free
basis in which the first piece carries the first `h` handles, the second piece carries the last
`k`, the circle is the surface word of the first `h` handles up to inversion and the outer circle
is the surface relator.

## Main results

* `StableMappingClass.exists_mulEquiv_free_of_amalgam`: the algebraic part.
* `StableMappingClass.exists_mulEquiv_split`: the basis.
-/

open Set Topology

noncomputable section

namespace StableMappingClass

open Surface Surface.FiniteOrderSimple FundamentalGroup

/-- The first `h` handles among `h + k`. -/
def firstHandles (h k : ℕ) :
    FreeGroup (Fin h ⊕ Fin h) →* FreeGroup (Fin (h + k) ⊕ Fin (h + k)) :=
  FreeGroup.map (Sum.map (Fin.castAdd k) (Fin.castAdd k))

/-- The last `k` handles among `h + k`. -/
def lastHandles (h k : ℕ) :
    FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin (h + k) ⊕ Fin (h + k)) :=
  FreeGroup.map (Sum.map (Fin.natAdd h) (Fin.natAdd h))

/-- A group which is the amalgam of a free group on `h` handles and a free group on `k` handles
and one more generator, that generator going to the surface word of the first, is free on `h + k`
handles. -/
theorem exists_mulEquiv_free_of_amalgam {Γ : Type} [Group Γ] {h k : ℕ}
    (jA : FreeGroup (Fin h ⊕ Fin h) →* Γ) (jB : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) →* Γ)
    (hx : jB (FreeGroup.of (Sum.inr 0)) = jA (surfaceRelator h))
    (huniv : ∀ (H : Type) [Group H] (f : FreeGroup (Fin h ⊕ Fin h) →* H)
      (f' : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) →* H),
      f' (FreeGroup.of (Sum.inr 0)) = f (surfaceRelator h) →
      ∃! Ψ : Γ →* H, Ψ.comp jA = f ∧ Ψ.comp jB = f') :
    ∃ e : Γ ≃* FreeGroup (Fin (h + k) ⊕ Fin (h + k)),
      (∀ a, e (jA a) = firstHandles h k a) ∧
      (∀ u, e (jB (FreeGroup.map Sum.inl u)) = lastHandles h k u) ∧
      e (jB (FreeGroup.of (Sum.inr 0))) = firstHandles h k (surfaceRelator h) := by
  let v : Fin (h + k) ⊕ Fin (h + k) → Γ := Sum.elim
    (Fin.addCases (fun i => jA (.of (.inl i))) fun i => jB (.of (.inl (.inl i))))
    (Fin.addCases (fun i => jA (.of (.inr i))) fun i => jB (.of (.inl (.inr i))))
  have hvA : (FreeGroup.lift v).comp (firstHandles h k) = jA := by
    ext (i | i) <;> simp [v, firstHandles]
  have hvB : (FreeGroup.lift v).comp (lastHandles h k) = jB.comp (FreeGroup.map Sum.inl) := by
    ext (i | i) <;> simp [v, lastHandles]
  let f' : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) →* FreeGroup (Fin (h + k) ⊕ Fin (h + k)) :=
    FreeGroup.lift (Sum.elim (fun x => lastHandles h k (FreeGroup.of x))
      fun _ => firstHandles h k (surfaceRelator h))
  obtain ⟨Ψ, ⟨hΨA, hΨB⟩, -⟩ := huniv _ (firstHandles h k) f' (by simp [f'])
  have hf' : f'.comp (FreeGroup.map Sum.inl) = lastHandles h k := by
    ext x
    simp [f']
  have hΨB' : (Ψ.comp jB).comp (FreeGroup.map Sum.inl) = lastHandles h k := by rw [hΨB, hf']
  have h1 : (FreeGroup.lift v).comp Ψ = MonoidHom.id Γ := by
    refine (huniv Γ jA jB hx).unique ⟨?_, ?_⟩ ⟨MonoidHom.id_comp _, MonoidHom.id_comp _⟩
    · rw [MonoidHom.comp_assoc, hΨA, hvA]
    · rw [MonoidHom.comp_assoc, hΨB]
      ext (x | x)
      · simpa [f'] using DFunLike.congr_fun hvB (FreeGroup.of x)
      · obtain rfl : x = 0 := Subsingleton.elim _ _
        simpa [f', hx] using DFunLike.congr_fun hvA (surfaceRelator h)
  have h2 : Ψ.comp (FreeGroup.lift v) = MonoidHom.id _ := by
    have hA' : ∀ a, Ψ (jA a) = firstHandles h k a := DFunLike.congr_fun hΨA
    have hB' : ∀ x, Ψ (jB (.of (.inl x))) = lastHandles h k (.of x) := fun x => by
      simpa using DFunLike.congr_fun hΨB' (FreeGroup.of x)
    ext (i | i) <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [v, hA', hB', firstHandles, lastHandles]
  refine ⟨MonoidHom.toMulEquiv Ψ (FreeGroup.lift v) h1 h2, fun a => DFunLike.congr_fun hΨA a,
    fun u => DFunLike.congr_fun hΨB' u, ?_⟩
  show Ψ (jB _) = _
  rw [hx]
  exact DFunLike.congr_fun hΨA _

variable {M : Type} [TopologicalSpace M] [LocallyPathConnectedSpace M]

/-- **The free group cut along a separating circle.**  The pieces `A` and `B` of types `(h, 1, 0)`
and `(k, 2, 0)` meet in the circle `γ`, which has the bicollar `φ`; `δ` is the other boundary
circle of `B`.  Then the group at `γ 1` has a basis in which `A` gives the words in the first `h`
handles, every word in the last `k` handles comes from `B`, `γ` is the word of the first `h`
handles up to inversion, and some loop of `B` around `δ` is the surface relator. -/
theorem exists_mulEquiv_split {U : Set M} (hU : IsOpen U) (φ : ↥U ≃ₜ Circle × ℝ)
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = univ) (hAB : A ∩ B ⊆ U)
    (hAU : ∀ u : ↥U, (u : M) ∈ A ↔ (φ u).2 ≤ 0) (hBU : ∀ u : ↥U, (u : M) ∈ B ↔ 0 ≤ (φ u).2)
    {γA : C(Circle, ↥A)} {γB : C(Circle, ↥B)} (hγA : ∀ z, (γA z : M) = φ.symm (z, 0)) {b : M}
    (hγA1 : (γA 1 : M) = b) (hγB1 : (γB 1 : M) = b) (hγ : ∀ z, (γA z : M) = γB z)
    {h k : ℕ} (hAt : IsOfType ↥A h 1 0) (hBt : IsOfType ↥B k 2 0)
    (hpA : ∀ z, ¬ IsPlanarAt (γA z)) (hpB : ∀ z, ¬ IsPlanarAt (γB z)) (δ : C(Circle, ↥B))
    (hδi : Function.Injective δ) (hpδ : ∀ z, ¬ IsPlanarAt (δ z))
    (hd : Disjoint (range γB) (range δ)) :
    ∃ (e : FundamentalGroup M b ≃* FreeGroup (Fin (h + k) ⊕ Fin (h + k))) (ε : ℤˣ)
      (y : FundamentalGroup ↥B (γB 1)),
      RepresentsLoop y δ ∧
      e (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hγB1 y) = surfaceRelator (h + k) ∧
      e (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hγA1 (circleClass γA)) =
        firstHandles h k (surfaceRelator h) ^ (ε : ℤ) ∧
      (∀ a, ∃ p, e (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hγA1 p) =
        firstHandles h k a) ∧
      (∀ u, ∃ q, e (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hγB1 q) =
        lastHandles h k u) := by
  have hφi : Function.Injective fun z : Circle => (φ.symm (z, (0 : ℝ)) : M) := fun z z' hz =>
    congrArg Prod.fst (φ.symm.injective (Subtype.ext hz))
  have hγAi : Function.Injective γA := fun z z' hz =>
    hφi (by simpa [← hγA] using congrArg Subtype.val hz)
  have hγBi : Function.Injective γB := fun z z' hz =>
    hφi (by simpa [← hγA, hγ] using congrArg Subtype.val hz)
  obtain ⟨ψ, ε, y₁, hψ, hy₁, hψ₁⟩ := exists_mulEquiv_two_circles hBt γB δ hγBi hδi hpB hpδ hd
  obtain ⟨eA, heA⟩ := exists_mulEquiv_one_circle hAt γA hγAi hpA ε
  let mA : FundamentalGroup ↥A (γA 1) →* FundamentalGroup M b :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hγA1
  let mB : FundamentalGroup ↥B (γB 1) →* FundamentalGroup M b :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hγB1
  let P : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) := FreeGroup.of (Sum.inr 0)
  have hm : mA (circleClass γA) = mB (circleClass γB) := by
    simp only [mA, mB, mapOfEq_apply, circleClass]
    exact congrArg fromPath (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => hγ _)))
  have hPψ : P = ψ (circleClass γB) ^ (ε : ℤ) := by
    rw [hψ, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  have hRA : surfaceRelator h = eA (circleClass γA) ^ (ε : ℤ) := by
    rw [heA, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  have hx : (mB.comp ψ.symm.toMonoidHom) P = (mA.comp eA.symm.toMonoidHom) (surfaceRelator h) := by
    rw [hPψ, hRA]
    simp [hm]
  obtain ⟨e, heA', heB', -⟩ := exists_mulEquiv_free_of_amalgam (mA.comp eA.symm.toMonoidHom)
    (mB.comp ψ.symm.toMonoidHom) hx fun H _ f f' hff => by
      obtain ⟨Θ, ⟨h1, h2⟩, hu⟩ := existsUnique_monoidHom_sides hU φ hA hB
        (isConnected_iff_connectedSpace.2 hAt.connectedSpace)
        (isConnected_iff_connectedSpace.2 hBt.connectedSpace) hcov hAB hAU hBU (γA := γA)
        (γB := γB) hγA hγA1 hγB1 hγ (f.comp eA.toMonoidHom) (f'.comp ψ.toMonoidHom) (by
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, heA, hψ, map_zpow, hff])
      refine ⟨Θ, ⟨?_, ?_⟩, fun Θ' h' => hu Θ' ⟨?_, ?_⟩⟩
      · rw [← MonoidHom.comp_assoc, h1]; ext a; simp
      · rw [← MonoidHom.comp_assoc, h2]; ext a; simp
      · rw [← h'.1]; ext a; simp [mA]
      · rw [← h'.2]; ext a; simp [mB]
  have hfirst : ∀ a, e (mA (eA.symm a)) = firstHandles h k a := heA'
  have hlast : ∀ u, e (mB (ψ.symm (FreeGroup.map Sum.inl u))) = lastHandles h k u := heB'
  have hcore : e (mA (circleClass γA)) = firstHandles h k (surfaceRelator h) ^ (ε : ℤ) := by
    rw [← eA.symm_apply_apply (circleClass γA), hfirst, heA, map_zpow]
  have hy : e (mB y₁) =
      lastHandles h k (surfaceRelator k) * firstHandles h k (surfaceRelator h) := by
    rw [← ψ.symm_apply_apply y₁, hψ₁, map_mul, map_mul, map_mul, hlast,
      show FreeGroup.of (Sum.inr 0) = P from rfl]
    exact congrArg (_ * ·) ((congrArg e hx).trans (hfirst _))
  -- go once round the separating circle
  refine ⟨e, ε, ψ.symm P * y₁ * (ψ.symm P)⁻¹, hy₁.conj _, ?_, hcore,
    fun a => ⟨eA.symm a, hfirst a⟩, fun u => ⟨ψ.symm (FreeGroup.map Sum.inl u), hlast u⟩⟩
  show e (mB _) = _
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hy,
    show e (mB (ψ.symm P)) = firstHandles h k (surfaceRelator h) from
      (congrArg e hx).trans (hfirst _),
    show surfaceRelator (h + k) = firstHandles h k (surfaceRelator h) *
      lastHandles h k (surfaceRelator k) from surfaceRelator_add h k]
  group

end StableMappingClass
