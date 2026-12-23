/-
Two fibrations of one manifold, one of them large, have one fibre subgroup.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverBase
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreCharacteristic
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Assembly
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Exists
import Canon.Manifold3.SeifertInvariants.Proofs.Spherical

/-!
# One fibre subgroup

A large symbol that is not excluded has an infinite orbifold group and every cyclic normal
subgroup of its Seifert group lies in that of the fibre. So every fibration of the manifold with
a symbol that is not excluded has the same fibre class up to sign, of infinite order, and the
same base orbifold.

## Main results

* `Manifold3.SeifertFibration.fibreClass_eq_or_eq_inv_of_large`: the fibre classes agree.
* `Manifold3.SeifertFibration.base_eq_of_large`: the bases agree.
* `Manifold3.SeifertFibration.isTriangle_of_isSmallBase`,
  `Manifold3.SeifertFibration.not_hasExceptionalSymbol_of_triangle`: inputs of the large case.
-/

open scoped Manifold
open NormalSurfaces.SeifertClass Finset FundamentalGroup

namespace Manifold3

/-- A normalised symbol that is not excluded keeps its fibre subgroup. -/
theorem SeifertSymbol.isFibreRigid {I : SeifertSymbol} (hI : I.IsNormalised)
    (hg : I.orientableBase = false → I.genus ≠ 0) (he : ¬ I.IsIsotopyExcluded) :
    IsFibreRigid I := by
  simp only [SeifertSymbol.IsIsotopyExcluded, not_or, not_and] at he
  obtain ⟨h1, h2, h3, h4⟩ := he
  refine ⟨hI, hg, fun ho hg => ?_, fun ho hg hc => ?_, fun ho hg => ?_, fun hX hsum => ?_⟩
  · have := h1 ho hg; omega
  · have := h2 ho hg hc; omega
  · have := h3 ho hg; omega
  obtain ⟨q1, q2, q3, q4⟩ := h4 hsum
  rcases hX with
    (⟨ho, hg, hc⟩ | ⟨ho, hg, hc, hn⟩ | ⟨ho, hg, hc⟩ | ⟨ho, hg, hc, hall⟩ | ⟨ho, hg, hc, hall⟩ |
      ⟨ho, hg, hc⟩) | ⟨ho, hg, hp⟩
  · exact h1 ho hg hc
  · exact h2 ho hg hc hn
  · exact h3 ho hg hc
  · exact q1 ho hg hc hall
  · exact q2 ho hg hc hall
  · exact q3 ho hg hc
  · exact q4 ho hg (by simp [hp])

/-- Over a spherical triangle the Euler number is not zero. -/
theorem SeifertSymbol.eulerSum_ne_zero_of_spherical {I : SeifertSymbol} (hI : I.IsNormalised)
    {c : ℕ} (hc : c = 3 ∨ c = 4 ∨ c = 5) (h : I.pairs.map Prod.fst = {2, 3, c}) :
    I.eulerSum ≠ 0 := by
  obtain ⟨x₁, hx₁, e₁, h'⟩ : ∃ x ∈ I.pairs, x.1 = 2 ∧
      (I.pairs.erase x).map Prod.fst = {3, c} := by
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 (show 2 ∈ I.pairs.map Prod.fst by simp [h])
    exact ⟨x, hx, e, by rw [Multiset.map_erase_of_mem _ _ hx, h, e]; simp⟩
  obtain ⟨x₂, hx₂, e₂, h''⟩ : ∃ x ∈ I.pairs.erase x₁, x.1 = 3 ∧
      ((I.pairs.erase x₁).erase x).map Prod.fst = {c} := by
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1
      (show 3 ∈ (I.pairs.erase x₁).map Prod.fst by simp [h'])
    exact ⟨x, hx, e, by rw [Multiset.map_erase_of_mem _ _ hx, h', e]; simp⟩
  obtain ⟨x₃, e₃, he₃⟩ := Multiset.map_eq_singleton.1 h''
  have hx₃ : x₃ ∈ I.pairs :=
    Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (e₃ ▸ Multiset.mem_singleton_self x₃))
  have hsum : I.pairs = x₁ ::ₘ x₂ ::ₘ {x₃} := by
    rw [← e₃, Multiset.cons_erase hx₂, Multiset.cons_erase hx₁]
  obtain ⟨a0, a1, -⟩ := hI x₁ hx₁
  obtain ⟨b0, b1, -⟩ := hI x₂ (Multiset.mem_of_mem_erase hx₂)
  obtain ⟨c0, c1, c2⟩ := hI x₃ hx₃
  obtain ⟨α₁, β₁⟩ := x₁
  obtain ⟨α₂, β₂⟩ := x₂
  obtain ⟨α₃, β₃⟩ := x₃
  simp only at e₁ e₂ he₃ a0 a1 b0 b1 c0 c1
  subst e₁ e₂ he₃
  obtain rfl : β₁ = 1 := by omega
  intro hz
  simp only [SeifertSymbol.eulerSum, hsum, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hz
  push_cast at hz
  rcases hc with rfl | rfl | rfl <;> push_cast at hz <;> field_simp at hz
  · have : (2 : ℤ) * 3 * 3 * I.b + 3 * 3 + 2 * 3 * β₂ + 2 * 3 * β₃ = 0 := by
      exact_mod_cast (by linarith : (2 : ℚ) * 3 * 3 * I.b + 3 * 3 + 2 * 3 * β₂ + 2 * 3 * β₃ = 0)
    omega
  · have : (2 : ℤ) * 3 * 4 * I.b + 3 * 4 + 2 * 4 * β₂ + 2 * 3 * β₃ = 0 := by
      exact_mod_cast (by linarith : (2 : ℚ) * 3 * 4 * I.b + 3 * 4 + 2 * 4 * β₂ + 2 * 3 * β₃ = 0)
    omega
  · have : (2 : ℤ) * 3 * 5 * I.b + 3 * 5 + 2 * 5 * β₂ + 2 * 3 * β₃ = 0 := by
      exact_mod_cast (by linarith : (2 : ℚ) * 3 * 5 * I.b + 3 * 5 + 2 * 5 * β₂ + 2 * 3 * β₃ = 0)
    omega

/-- The orbifold group of a large symbol that is not excluded is infinite. -/
theorem SeifertSymbol.infinite_orbifoldGroup_of_large {I : SeifertSymbol} (hI : I.IsNormalised)
    (hg : I.orientableBase = false → I.genus ≠ 0) (he : ¬ I.IsIsotopyExcluded)
    (hs : ¬ I.IsSmallBase) {r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (hp : I.pairs = univ.val.map fun i => (α i, β i)) :
    Infinite (OrbifoldGroup I.orientableBase I.genus α) := by
  have hR := I.isFibreRigid hI hg he
  by_cases hX : I.IsExceptional
  · rcases hX with ⟨ho, hg', h⟩ | ⟨ho, hg', h, h'⟩ | ⟨ho, hg', h⟩ | ⟨ho, hg', h, -⟩ |
      ⟨ho, hg', h, -⟩ | ⟨ho, hg', h⟩
    · have := hR.three_le ho hg'; omega
    · have := hR.count_two ho hg' h; omega
    · have := hR.two_le ho hg'; omega
    all_goals
      refine infinite_orbifoldGroup (two_le_of_pairs hI hp) hg (fun h0 h1 => ?_) fun h0 h1 => ?_
    all_goals first
      | exact absurd (ho.symm.trans h0) (by decide)
      | omega
      | exact Or.inl (le_of_eq (by simpa [hp] using h.symm))
      | exact le_of_eq (by simpa [hp] using h.symm)
  refine infinite_orbifoldGroup_of_symbol hI hX hg hp ?_
  rcases baseChar_cases hI hX hg with h | ⟨ho, hg1, hp0⟩ | ⟨ho, hg0, hm⟩
  · exact h.le
  · simp [baseChar, ho, hg1, hp0]
  by_contra hpos
  rw [not_le] at hpos
  refine hs ⟨ho, hg0, ?_, ?_⟩
  · simp only [rigidTriples, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h <;> simpa using congrArg Multiset.card h
  simp only [rigidTriples, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h
  · exact I.eulerSum_ne_zero_of_spherical hI (Or.inl rfl) h
  · exact I.eulerSum_ne_zero_of_spherical hI (Or.inr (Or.inl rfl)) h
  · exact I.eulerSum_ne_zero_of_spherical hI (Or.inr (Or.inr rfl)) h
  all_goals
    rw [baseChar_of_triple ho hg0 h] at hpos
    norm_num at hpos

namespace SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S S' : SeifertFibration M} {I I' : SeifertSymbol}

/-- Two fibrations, one of them large: their fibre classes agree, and so do their bases. -/
theorem fibre_and_base_of_large (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (he : ¬ I.IsIsotopyExcluded) (hs : ¬ I.IsSmallBase) (hI' : I'.IsNormalised)
    (hS' : S'.HasInvariants o I') (he' : ¬ I'.IsIsotopyExcluded) :
    (∀ {x : M} {d d' : FundamentalGroup M x}, IsFibreClass S d → IsFibreClass S' d' →
        ¬ IsOfFinOrder d ∧ (d' = d ∨ d' = d⁻¹)) ∧
      I.orientableBase = I'.orientableBase ∧ I.genus = I'.genus ∧
      I.pairs.map Prod.fst = I'.pairs.map Prod.fst := by
  have hg := genus_ne_zero_of_hasInvariants hS
  have hg' := genus_ne_zero_of_hasInvariants hS'
  obtain ⟨r, α, β, hp, ⟨P⟩⟩ := exists_markedPresentation hS
  obtain ⟨r', α', β', hp', ⟨P'⟩⟩ := exists_markedPresentation hS'
  have := I.infinite_orbifoldGroup_of_large hI hg he hs hp
  have hR := I.isFibreRigid hI hg he
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  let γ : Path (P.basePoint : M) (P'.basePoint : M) := PathConnectedSpace.somePath _ _
  obtain ⟨hinf', hsign, hε, hgen, hfst⟩ := exists_baseEquiv_of_symbol hR
    (I'.isFibreRigid hI' hg' he') hp hp'
    ((P.presentation.trans (fundamentalGroupMulEquivOfPath γ)).trans P'.presentation.symm)
  refine ⟨fun {x d d'} hd hd' => ?_, hε, hgen, hfst⟩
  let η : Path (P'.basePoint : M) x := PathConnectedSpace.somePath _ _
  let δ : Path (P.basePoint : M) x := γ.trans η
  set F := P.presentation (PresentedGroup.of none) with hF
  have hFd : IsFibreClass S (fundamentalGroupMulEquivOfPath δ F) :=
    P.isFibreClass_fibre.mulEquivOfPath hM δ
  have hFinf : ¬ IsOfFinOrder (fundamentalGroupMulEquivOfPath δ F) := by
    intro h
    have h1 := (fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom.isOfFinOrder h
    have h2 := P.presentation.symm.toMonoidHom.isOfFinOrder h1
    exact hR.not_isOfFinOrder hp _ (by simpa [hF] using h2)
  -- the same element is a fibre class of the other fibration
  have hF' : IsFibreClass S' (fundamentalGroupMulEquivOfPath γ F) := by
    have hP' := P'.isFibreClass_fibre
    rcases hsign with e | e <;> rw [MulEquiv.trans_apply, MulEquiv.trans_apply,
      MulEquiv.symm_apply_eq] at e <;> rw [hF, e]
    · exact hP'
    · rw [map_inv]; exact hP'.inv
  have hFd' : IsFibreClass S' (fundamentalGroupMulEquivOfPath δ F) := by
    rw [fundamentalGroupMulEquivOfPath_trans]
    exact hF'.mulEquivOfPath hM η
  refine ⟨?_, ?_⟩
  · rcases hFd.eq_or_eq_inv hd with e | e <;> rw [e]
    · exact hFinf
    · exact fun h => hFinf (by simpa using h.inv)
  · rcases hFd'.eq_or_eq_inv hd' with e | e <;> rcases hFd.eq_or_eq_inv hd with e' | e' <;>
      simp [e, e']

/-- **The fibre classes agree up to sign.** -/
theorem fibreClass_eq_or_eq_inv_of_large (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (he : ¬ I.IsIsotopyExcluded) (hs : ¬ I.IsSmallBase) (hI' : I'.IsNormalised)
    (hS' : S'.HasInvariants o I') (he' : ¬ I'.IsIsotopyExcluded) {x : M}
    {d d' : FundamentalGroup M x} (hd : IsFibreClass S d) (hd' : IsFibreClass S' d') :
    ¬ IsOfFinOrder d ∧ (d' = d ∨ d' = d⁻¹) :=
  (fibre_and_base_of_large hI hS he hs hI' hS' he').1 hd hd'

/-- **The bases agree.** -/
theorem base_eq_of_large (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (he : ¬ I.IsIsotopyExcluded) (hs : ¬ I.IsSmallBase) (hI' : I'.IsNormalised)
    (hS' : S'.HasInvariants o I') (he' : ¬ I'.IsIsotopyExcluded) :
    I.orientableBase = I'.orientableBase ∧ I.genus = I'.genus ∧
      I.pairs.map Prod.fst = I'.pairs.map Prod.fst :=
  (fibre_and_base_of_large hI hS he hs hI' hS' he').2

/-- A fibre class of one fibration has a power that is a power of a fibre class of the other. -/
theorem exists_zpow_eq_zpow_of_large (hI : I.IsNormalised)
    (hS : S.HasInvariants o I) (he : ¬ I.IsIsotopyExcluded) (hs : ¬ I.IsSmallBase)
    (hI' : I'.IsNormalised) (hS' : S'.HasInvariants o I') (he' : ¬ I'.IsIsotopyExcluded) {x : M}
    {d d' : FundamentalGroup M x} (hd : IsFibreClass S d) (hd' : IsFibreClass S' d') :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ d ^ m = d' ^ n := by
  rcases (fibreClass_eq_or_eq_inv_of_large hI hS he hs hI' hS' he' hd hd').2 with e | e
  · exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp [e]⟩
  · exact ⟨1, -1, one_ne_zero, by norm_num, by simp [e]⟩

/-- A small fibration leaves triangles to the others. -/
theorem isTriangle_of_isSmallBase (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (he : ¬ I.IsIsotopyExcluded) (hsmall : I.IsSmallBase) (hI' : I'.IsNormalised)
    (hS' : S'.HasInvariants o I') (he' : ¬ I'.IsIsotopyExcluded) :
    SeifertIsotopy.IsTriangle I' := by
  by_contra ht
  obtain ⟨h₁, h₂, h₃⟩ := base_eq_of_large hI' hS' he'
    (fun h => ht ⟨h.1, h.2.1, h.2.2.1⟩) hI hS he
  refine ht ⟨h₁.trans hsmall.1, h₂.trans hsmall.2.1, ?_⟩
  simpa [hsmall.2.2.1] using congrArg Multiset.card h₃

/-- With no excluded symbol, a triangle that is not small makes the manifold not exceptional. -/
theorem not_hasExceptionalSymbol_of_triangle
    (hexcl : ∀ (S : SeifertFibration M) (J : SeifertSymbol),
      J.IsNormalised → S.HasInvariants o J → ¬ J.IsIsotopyExcluded)
    (hI : I.IsNormalised) (hS : S.HasInvariants o I) (ht : SeifertIsotopy.IsTriangle I)
    (hs : ¬ I.IsSmallBase) : ¬ HasExceptionalSymbol o := by
  rintro ⟨T, J, hJ, hT, hX⟩
  have heJ := hexcl T J hJ hT
  obtain ⟨h₁, h₂, h₃⟩ := base_eq_of_large hI hS (hexcl S I hI hS) hs hJ hT heJ
  have hc : Multiset.card J.pairs = 3 := by
    simpa [ht.2.2] using (congrArg Multiset.card h₃).symm
  have ho : J.orientableBase = true := h₁ ▸ ht.1
  rcases hX with ⟨-, -, h⟩ | h | ⟨h, -, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
  · omega
  · exact heJ (Or.inr (Or.inl h))
  · exact absurd (ho.symm.trans h) (by decide)
  · omega
  · exact absurd (ho.symm.trans h) (by decide)
  · exact absurd (ho.symm.trans h) (by decide)

end SeifertFibration

end Manifold3
