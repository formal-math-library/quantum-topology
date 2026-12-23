/-
The quantum group acts on realized powers of 1⁺ as on words.
-/
import Canon.Lemmas.QuantumGroup.ExteriorWordRep
import Canon.Lemmas.WebCategory.CKM.Realized

/-!
# Powers of `1⁺` in a realization by exterior powers

In a realization of the exterior algebra model over `U_q(sl_n)` whose strand `1⁺` is the natural
representation, the generators act on the powers of `1⁺` by the operators on words.

* `Skein.CKM.ρ_wordEquiv`: the action in the coordinates of words.
* `Skein.CKM.full_of_natural`: such a realization is full.
-/

open CategoryTheory MonoidalCategory Skein Skein.PlanarWebSignature Skein.PlanarWebCategory
open PresentedBicategory QuantumGroup TensorProduct

namespace Skein.CKM

section

variable {n : ℕ} {K : Type*} [Field K]

/-- A letter in front of the states of words. -/
theorem consLists_wordStates {m : ℕ} (z : Fin n) (y : (Fin m → Fin n) →₀ K) :
    StrandRealization.consLists K (Finset (Fin n))
        (Finsupp.single {z} (1 : K) ⊗ₜ[K] wordStates K y) =
      wordStates K (QuantumSchurWeyl.prepend z y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, tmul_add, hf, hg]
  | single f c =>
    simp [wordStates, QuantumSchurWeyl.prepend, wordState, List.ofFn_succ]

end

variable {n : ℕ} {K : Type} [Field K] {q : Kˣ} [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]
  (R : StrandRealization (model n q)
    (Uq K q (RootDatum.rootLattice (glCartan n)))) (hn : 1 < n)
  (Φ : R.obj (upward ⟨1, Nat.one_pos, hn⟩) ≅ exteriorPower n q 1)

/-- The powers of `1⁺` as tensor powers of the natural representation. -/
noncomputable def powerIso : ∀ m, tensorWord R.obj (ones hn m) ≅ exteriorPower.vectorPower n q m
  | 0 => Iso.refl _
  | m + 1 => Φ ⊗ᵢ powerIso m

variable (hΦ : ∀ z, R.coord _ (Φ.inv.1 (Finsupp.single (exteriorPower.letterSet n z) (1 : K))) =
  Finsupp.single {z} 1)
include hΦ

/-- The coordinates of the tensor powers are the words. -/
theorem wordCoord_powerIso : ∀ m (x : (exteriorPower.vectorPower n q m).V),
    R.wordCoord (ones hn m) ((powerIso R hn Φ m).inv.1 x) =
      wordStates K (exteriorPower.wordEquiv n q m x)
  | 0, (x : K) => by
    change Finsupp.single [] x = wordStates K (exteriorPower.unitEquiv n x)
    simp [wordStates, exteriorPower.unitEquiv, wordState]
  | m + 1, x => by
    suffices h : R.wordCoord (ones hn (m + 1)) ∘ₗ (powerIso R hn Φ (m + 1)).inv.1 =
        wordStates K ∘ₗ (exteriorPower.wordEquiv n q (m + 1)).toLinearMap from
      LinearMap.congr_fun h x
    refine TensorProduct.ext' fun a y => ?_
    change StrandRealization.consLists K _ (R.coord _ (Φ.inv.1 a) ⊗ₜ[K]
        R.wordCoord (ones hn m) ((powerIso R hn Φ m).inv.1 y)) =
      wordStates K (exteriorPower.consEquiv n m (a ⊗ₜ[K] exteriorPower.wordEquiv n q m y))
    rw [wordCoord_powerIso m y]
    induction a using Finsupp.induction_linear with
    | zero => simp only [map_zero, zero_tmul]; erw [map_zero, map_zero, zero_tmul, map_zero]
    | add f g hf hg =>
      simp only [add_tmul, map_add]
      erw [map_add, map_add, add_tmul, map_add]
      rw [hf, hg]
    | single S c =>
      obtain ⟨z, rfl⟩ := (exteriorPower.letterSet_bijective n).2 S
      rw [show Finsupp.single (exteriorPower.letterSet n z) c =
          c • Finsupp.single (exteriorPower.letterSet n z) (1 : K) by simp]
      erw [map_smul, map_smul, ← smul_tmul', ← smul_tmul', map_smul, hΦ z,
        consLists_wordStates, map_smul, map_smul, exteriorPower.consEquiv_tmul]

/-- The action on a power of `1⁺` in the coordinates of words. -/
theorem ρ_wordEquiv (m : ℕ) (u : Uq K q (RootDatum.rootLattice (glCartan n)))
    (w : (tensorWord R.obj (ones hn m)).V) :
    wordEquiv R hn m ((tensorWord R.obj (ones hn m)).ρ u w) =
      exteriorPower.wordRep n q m u (wordEquiv R hn m w) := by
  have e : ∀ x, wordEquiv R hn m ((powerIso R hn Φ m).inv.1 x) =
      exteriorPower.wordEquiv n q m x := fun x =>
    wordStates_injective ((wordStates_wordEquiv R hn m _).trans (wordCoord_powerIso R hn Φ hΦ m x))
  obtain ⟨x, rfl⟩ : ∃ x, (powerIso R hn Φ m).inv.1 x = w :=
    ⟨(powerIso R hn Φ m).hom.1 w,
      LinearMap.congr_fun (congrArg Subtype.val (powerIso R hn Φ m).hom_inv_id) w⟩
  have h := LinearMap.congr_fun ((powerIso R hn Φ m).inv.2 u) x
  rw [e]
  refine Eq.trans ?_ ((e _).trans (LinearMap.congr_fun (exteriorPower.wordEquiv_isRepHom n q m u) x))
  exact congrArg _ h.symm

variable (hpiece : ∀ p : (signature n).Piece, ∃ φ : tensorWord R.obj p.dom ⟶ tensorWord R.obj p.cod,
    R.Realizes (layer K [] p []) φ)
  (hrel : ∀ {x y : List (signature n).Colour} {m : (signature n).Diagram K},
    m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (relations n q)) () x y →
    ∀ w ∈ Finsupp.supported K K ((model n q).states x), stateOp (model n q).loc m w = 0)

/-- A realization by the exterior powers is full. -/
theorem full_of_natural (hv : ∀ i : ℤ, q ^ i = 1 → i = 0) :
    (StrandRealization.functor hpiece hrel).Full := by
  have node : ∀ a b : Fin n, (b : ℕ) = a + 1 →
      ∃ i : Fin (n - 1), exteriorPower.lower i = a ∧ exteriorPower.upper i = b :=
    fun a b hab => exteriorPower.exists_node n hab
  refine full_of_realization R hv hpiece hrel hn
    (fun a b hab => Uq.K K q _ (Finsupp.single (node a b hab).choose 1))
    (fun a b hab => Uq.E K q _ (node a b hab).choose)
    (fun a b hab => Uq.F K q _ (node a b hab).choose) ?_ ?_ ?_ <;>
  intro a b hab m w <;>
  refine (ρ_wordEquiv R hn Φ hΦ m _ w).trans ?_ <;>
  obtain ⟨h1, h2⟩ := (node a b hab).choose_spec
  · rw [(exteriorPower.wordRep_eq n q m _).1]
    simp only [exteriorPower.ratio, h1, h2]
  · rw [(exteriorPower.wordRep_eq n q m _).2.1, h1, h2]
  · rw [(exteriorPower.wordRep_eq n q m _).2.2, h1, h2]

end Skein.CKM
