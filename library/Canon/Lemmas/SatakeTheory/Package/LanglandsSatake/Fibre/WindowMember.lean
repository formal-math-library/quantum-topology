import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftDelta
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyTorsorSlices
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.InclusionGraph
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PushforwardIdentity

/-!
# The windows at the origin of the parameters

From the index where a system is stable its member of level `N + c` is the direct image of that of
level `N` along the inclusions of the ambients, and the locus of the lift to graphs is the fibre
of the torsor of the family at the origin.

## Main results

* `LanglandsSatake.nonempty_pushforward_windowLevelHom_iso`
* `LanglandsSatake.mem_graphLocus_iff_rationalSlice_mem_familyTorsor`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

omit [CharZero k] in
/-- The composite of inclusions of ambients is a closed immersion. -/
theorem isClosedImmersion_windowLevelHom (N : ℕ) :
    ∀ c, IsClosedImmersion (windowLevelHom ρ N c).left
  | 0 => inferInstanceAs (IsClosedImmersion (𝟙 (ρ.latticeAmbient N k).left))
  | c + 1 => by
    have := isClosedImmersion_windowLevelHom N c
    have := ρ.isClosedImmersion_ambientInclusion (N + c) k
    exact inferInstanceAs
      (IsClosedImmersion ((windowLevelHom ρ N c).left ≫ (ρ.ambientInclusion (N + c) k).left))

/-- **The members of a system** from the index where it is stable are direct images of each
other. -/
theorem nonempty_pushforward_windowLevelHom_iso
    (A : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)) {N : ℕ}
    (hN : A.start ≤ N) : ∀ c : ℕ, Nonempty ((pushforwardDModule (windowLevelHom ρ N c)).obj
      (StableSystem.obj A N) ≅ StableSystem.obj A (N + c))
  | 0 => by
    obtain ⟨e⟩ := nonempty_pushforwardDModule_id_iso (ρ.latticeAmbient N k)
    exact ⟨e.app _⟩
  | c + 1 => by
    obtain ⟨e⟩ := nonempty_pushforward_windowLevelHom_iso A hN c
    have := isClosedImmersion_windowLevelHom ρ N c
    have := ρ.isClosedImmersion_ambientInclusion (N + c) k
    obtain ⟨h⟩ := nonempty_pushforwardDModule_comp_iso (windowLevelHom ρ N c)
      (ρ.ambientInclusion (N + c) k)
    exact ⟨(h.app _).symm ≪≫ (pushforwardDModule (ρ.ambientInclusion (N + c) k)).mapIso e ≪≫
      A.iso (N + c) (hN.trans (Nat.le_add_right N c))⟩

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {R : Type u} [CommRing R]
  [Algebra k R] {X₀ : Type u} [AddCommGroup X₀] [Module.Free ℤ X₀] [Module.Finite ℤ X₀]

/-- **The locus of the lift is the fibre of the torsor at the origin.** -/
theorem mem_graphLocus_iff_rationalSlice_mem_familyTorsor (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X₀) {N a B : ℕ} (hB : N + a = B) {s : R} {φ : R →ₐ[k] k}
    (h0 : φ s = 0)
    (hclosed : (familyTorsor ρ a B N s : Set (graphAmbient ρ a B ⨯ baseOver k R).left) ∩
      closedPoints _ ⊆ twistedPoints ρ a B N s)
    (x : (graphAmbient ρ a B).left) :
    x ∈ graphLocus ρ a B ↔
      (rationalSlice φ (graphAmbient ρ a B)).left x ∈ familyTorsor ρ a B N s := by
  obtain rfl : B = a + N := hB.symm.trans (Nat.add_comm N a)
  rw [← SetLike.mem_coe, coe_graphLocus, ← preimage_familyTorsor_zero φ hG P h0 hclosed]
  rfl

end SatakePackage.LanglandsSatake

end
