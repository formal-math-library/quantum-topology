/-
The coordinate ring of a connected reductive group is finitely generated.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.CharacterVariety
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalCoordinates
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalIntegral
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalRootVectors
import Canon.Lemmas.ShortProofs.GoodLocus.HopfFiniteType

/-!
# `O(G)` is finitely generated

The ordered products of root vectors and coweights span `U(𝔤)`, so the coordinates on the big
cell embed `O(G)` in a finitely generated domain, and a commutative Hopf algebra in such a domain
is finitely generated.  With complete reducibility this makes the good locus of the character
variety open.

## Main results

* `ShortProofs.GoodLocus.finiteType_classicalFunctions`.
* `ShortProofs.GoodLocus.isOpen_goodLocus_classicalFunctions`.
-/

noncomputable section

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra
  ChainFactorization ClassicalCharacterVariety

set_option backward.isDefEq.respectTransparency false

namespace ShortProofs.GoodLocus

universe u v

variable {I : Type u} [Fintype I] {Λ : Type v} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- An ordered monomial in a joined family is the monomial in the second part times that in the
first. -/
theorem orderedMonomial_append {B : Type*} [Ring B] {m n : ℕ} (a : Fin m → B) (b : Fin n → B)
    (k : Fin (m + n) → ℕ) :
    Classical.orderedMonomial (Fin.append a b) k =
      Classical.orderedMonomial b (fun r => k (Fin.natAdd m r)) *
        Classical.orderedMonomial a (fun r => k (Fin.castAdd n r)) := by
  have h : (fun r => Fin.append a b r ^ k r) =
      Fin.append (fun r => a r ^ k (Fin.castAdd n r)) fun r => b r ^ k (Fin.natAdd m r) := by
    funext r
    induction r using Fin.addCases with
    | left r => rw [Fin.append_left, Fin.append_left]
    | right r => rw [Fin.append_right, Fin.append_right]
  rw [Classical.orderedMonomial, h, List.ofFn_fin_append, List.reverse_append, List.prod_append]
  rfl

variable (G : ReductiveDatum I Λ)

/-- **`O(G)` embeds in a finitely generated domain.** -/
theorem exists_injective_cellHom :
    ∃ (R : Type v) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R)
      (_ : Algebra.FiniteType ℂ R) (θ : ClassicalFunctions G →ₐ[ℂ] R), Function.Injective θ := by
  obtain ⟨n, x, m, μ, hx, hspan⟩ := exists_rootVectors G
  choose β hβ hβx using hx
  obtain ⟨R, _, _, _, _, θ, hθ⟩ :=
    exists_cellHom G n x fun r => ⟨(hβx r).1, β r, hβ r, (hβx r).2⟩
  refine ⟨R, ‹_›, ‹_›, ‹_›, ‹_›, θ, (injective_iff_map_eq_zero θ).2 fun f hf => ?_⟩
  let hs : Fin m → G.envelopingAlgebra ℂ := fun j => ι G ℂ (lieAlgebra.h G ℂ (μ j))
  let y : Fin (m + n) → G.envelopingAlgebra ℂ := Fin.append hs x
  have hy : ∀ r, y r ∈ LinearMap.range (ιLinear G ℂ) := fun r => by
    induction r using Fin.addCases with
    | left r => exact ⟨_, (Fin.append_left hs x r).symm⟩
    | right r => simpa [y] using (hβx r).1
  have hspan' : LinearMap.range (ιLinear G ℂ) ≤ Submodule.span ℂ (Set.range y) := by
    refine hspan.trans (sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_))
    · rintro _ ⟨r, rfl⟩
      exact ⟨Fin.natAdd m r, Fin.append_right hs x r⟩
    · rintro _ ⟨r, rfl⟩
      exact ⟨Fin.castAdd n r, Fin.append_left hs x r⟩
  have hcomm : ∀ r s, y r * y s - y s * y r ∈ Submodule.span ℂ (Set.range y) := fun r s => by
    obtain ⟨a, ha⟩ := hy r
    obtain ⟨b, hb⟩ := hy s
    exact hspan' ⟨⁅a, b⁆, by rw [← ha, ← hb]; exact ι_lie G ℂ a b⟩
  have htop : Algebra.adjoin ℂ (Set.range y) = ⊤ := by
    refine eq_top_iff.2 ((adjoin_range_ιLinear G ℂ).ge.trans (Algebra.adjoin_le fun a ha => ?_))
    exact Algebra.span_le_adjoin ℂ _ (hspan' ha)
  refine functional_injective G (LinearMap.ext fun a => ?_)
  rw [map_zero, LinearMap.zero_apply]
  have ha : a ∈ Submodule.span ℂ (Set.range fun k : Fin (m + n) → ℕ =>
      (List.ofFn fun r => y r ^ k r).reverse.prod) :=
    Classical.adjoin_le_span_orderedMonomial y hcomm (htop.ge trivial)
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    have hp : Classical.orderedMonomial hs (fun r => k (Fin.castAdd n r)) ∈
        Algebra.adjoin ℂ (Set.range fun ν => ι G ℂ (lieAlgebra.h G ℂ ν)) := by
      refine list_prod_mem fun a ha => ?_
      rw [List.mem_reverse, List.mem_ofFn] at ha
      obtain ⟨r, rfl⟩ := ha
      exact pow_mem (Algebra.subset_adjoin (Set.mem_range_self (μ r))) _
    obtain ⟨L, hL⟩ := hθ (fun r => k (Fin.natAdd m r)) _ hp
    change functional G f (Classical.orderedMonomial (Fin.append hs x) k) = 0
    rw [orderedMonomial_append, hL, hf, map_zero]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul c u _ hu => rw [map_smul, hu, smul_zero]

/-- **`O(G)` is finitely generated.** -/
theorem finiteType_classicalFunctions : Algebra.FiniteType ℂ (ClassicalFunctions G) := by
  obtain ⟨R, _, _, _, _, θ, hθ⟩ := exists_injective_cellHom G
  exact finiteType_of_injective θ hθ

/-- **The good locus of the character variety of `G` is open.** -/
theorem isOpen_goodLocus_classicalFunctions (g : ℕ) :
    IsOpen (goodLocus (ClassicalFunctions G) g) := by
  have := isDomain_classicalFunctions G
  have := finiteType_classicalFunctions G
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
  exact isOpen_goodLocus hμ

end ShortProofs.GoodLocus

end
