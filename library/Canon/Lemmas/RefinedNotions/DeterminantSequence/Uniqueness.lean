/-
The Mayer–Vietoris sequence gives a single isomorphism of determinant lines.
-/
import Canon.Lemmas.RefinedNotions.DeterminantSequence.MayerVietorisComposite
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.OutgoingValues

/-!
# The isomorphism of lines that a Mayer–Vietoris sequence gives

## Main statements

* `RefinedNotions.DeterminantSequence.exists_corresponds`: the groups of an exact sequence have bases
  that correspond, and those of two of them are arbitrary.
* `RefinedNotions.DeterminantSequence.isMayerVietoris_iff`: the isomorphism of lines by which sections
  over composite surfaces are multiplied is the only one that the Mayer–Vietoris sequence gives.
-/

open AlgebraicTopology hiding restrictPair
open ChainFactorization DetCohomology Function Module Set StatementNotions StatementNotions.OpenModuli
open scoped TensorProduct

universe u v w

noncomputable section

namespace RefinedNotions.DeterminantSequence

section Volumes

variable {A₀ B₀ C₀ A₁ B₁ C₁ : Type w} [AddCommGroup A₀] [AddCommGroup B₀] [AddCommGroup C₀]
  [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁] {f₀ : A₀ →ₗ[ℤ] C₀} {g₀ : C₀ →ₗ[ℤ] B₀}
  {δ : B₀ →ₗ[ℤ] A₁} {f₁ : A₁ →ₗ[ℤ] C₁} {g₁ : C₁ →ₗ[ℤ] B₁} {p q r t e : ℕ}
  {x₀ y₀ : Basis (Fin p) ℤ A₀} {x₁ y₁ : Basis (Fin (p + q)) ℤ C₀} {x₂ y₂ : Basis (Fin (r + q)) ℤ B₀}
  {x₃ y₃ : Basis (Fin (r + t)) ℤ A₁} {x₄ y₄ : Basis (Fin (t + e)) ℤ C₁} {x₅ y₅ : Basis (Fin e) ℤ B₁}

theorem volume_eq {V : Type w} [AddCommGroup V] {n : ℕ} (b b' : Basis (Fin n) ℤ V) :
    volume b' = b.det b' • volume b :=
  alternatingMap_eq b (ExteriorAlgebra.ιMulti ℤ _) b'

/-- Bases correspond if the determinants of the changes from corresponding ones multiply. -/
theorem Corresponds.of_det_eq (H : Corresponds f₀ g₀ δ f₁ g₁ x₀ x₁ x₂ x₃ x₄ x₅)
    (h : x₁.det y₁ * x₄.det y₄ = x₂.det y₂ * x₅.det y₅ * (x₀.det y₀ * x₃.det y₃)) :
    Corresponds f₀ g₀ δ f₁ g₁ y₀ y₁ y₂ y₃ y₄ y₅ := by
  obtain ⟨u, hu, w, hw, v, hv, u', hu', l₁, l₂, l₃, l₄, l₅⟩ := H
  have h₀ := Int.isUnit_mul_self (x₀.isUnit_det y₀)
  have h₁ := Int.isUnit_mul_self (x₁.isUnit_det y₁)
  have h₂ := Int.isUnit_mul_self (x₂.isUnit_det y₂)
  have h₃ := Int.isUnit_mul_self (x₃.isUnit_det y₃)
  have h₄ := Int.isUnit_mul_self (x₄.isUnit_det y₄)
  have h₅ := Int.isUnit_mul_self (x₅.isUnit_det y₅)
  refine ⟨(x₀.det y₀ * x₁.det y₁) • u, Submodule.smul_mem _ _ hu,
    (x₀.det y₀ * x₁.det y₁ * x₂.det y₂) • w, Submodule.smul_mem _ _ hw,
    (x₀.det y₀ * x₁.det y₁ * x₂.det y₂ * x₃.det y₃) • v, Submodule.smul_mem _ _ hv,
    x₅.det y₅ • u', Submodule.smul_mem _ _ hu', ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [volume_eq x₀ y₀, volume_eq x₁ y₁, volume_eq x₂ y₂, volume_eq x₃ y₃, volume_eq x₄ y₄,
      volume_eq x₅ y₅, l₁, l₂, l₃, l₄, l₅, map_zsmul, smul_mul_assoc, mul_smul_comm, smul_smul]
  all_goals congr 1
  · linear_combination -x₁.det y₁ * h₀
  · linear_combination -x₂.det y₂ * (x₁.det y₁ * x₁.det y₁ * h₀ + h₁)
  · linear_combination -x₃.det y₃ * (x₂.det y₂ * x₂.det y₂ * (x₁.det y₁ * x₁.det y₁ * h₀ + h₁) + h₂)
  · linear_combination x₁.det y₁ * h - x₄.det y₄ * h₁

theorem exists_det_eq {V : Type w} [AddCommGroup V] {n : ℕ} (b : Basis (Fin n) ℤ V) (i : Fin n)
    (ε : ℤˣ) : ∃ b' : Basis (Fin n) ℤ V, b.det b' = ε := by
  refine ⟨b.unitsSMul (Pi.mulSingle i ε), ?_⟩
  rw [Basis.det_unitsSMul_self, ← Units.coe_prod, Finset.prod_pi_mulSingle',
    if_pos (Finset.mem_univ i)]

/-- If the last group is zero, the groups of the pieces have arbitrary bases, and bases of the other
groups correspond to them. -/
theorem exists_corresponds [Module.Finite ℤ A₀] [Module.Free ℤ A₀] [Module.Finite ℤ B₀]
    [Module.Free ℤ B₀] [Module.Finite ℤ A₁] [Module.Free ℤ A₁] [Subsingleton B₁] (h₀ : Injective f₀)
    (h₁ : Exact f₀ g₀) (h₂ : Exact g₀ δ) (h₃ : Exact δ f₁) (h₄ : Exact f₁ g₁) {ι : Type*} {m n : ℕ}
    (b : Basis ι ℤ C₀) (s : ι ≃ Fin m) (b' : Basis (Fin n) ℤ C₁) (w : Basis (Fin 0) ℤ B₁) :
    ∃ (p q r : ℕ) (e : m = p + q) (a : Basis (Fin p) ℤ A₀) (c : Basis (Fin (r + q)) ℤ B₀)
      (a' : Basis (Fin (r + n)) ℤ A₁),
      Corresponds (t := n) (e := 0) f₀ g₀ δ f₁ g₁ a (b.reindex (s.trans (finCongr e))) c a' b'
        w := by
  have := Module.Finite.of_basis (b.reindex s)
  have := Module.Free.of_basis b'
  obtain ⟨p, q, r, t, e, x₀, x₃, x₂, x₅, x₁, x₄, k₀, k₁, k₂, k₃, k₄⟩ :=
    exists_bases_of_exact h₀ h₁ h₂ h₃ h₄ (surjective_to_subsingleton g₁)
  obtain rfl := Fin.equiv_iff_eq.1 ⟨w.indexEquiv x₅⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨b'.indexEquiv x₄⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨(b.reindex s).indexEquiv x₁⟩
  have hx := corresponds_of_adapted k₀ k₁ k₂ k₃ k₄
  obtain ⟨ε, hε⟩ := (x₁.isUnit_det (b.reindex s)).mul (x₄.isUnit_det b')
  suffices h : ∃ (a : Basis (Fin p) ℤ A₀) (c : Basis (Fin (r + q)) ℤ B₀)
      (a' : Basis (Fin (r + n)) ℤ A₁), x₂.det c * (x₀.det a * x₃.det a') = ε by
    obtain ⟨a, c, a', h⟩ := h
    exact ⟨p, q, r, rfl, a, c, a', hx.of_det_eq (by simpa [h, Basis.det_isEmpty] using hε.symm)⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rcases Nat.eq_zero_or_pos (r + q) with hq | hq
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hq
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨x₀, x₂, x₃, by simp [hε, Basis.det_isEmpty]⟩
      · exact (exists_det_eq x₃ ⟨0, by simpa⟩ ε).elim fun a' h => ⟨x₀, x₂, a', by simp [h]⟩
    · exact (exists_det_eq x₂ ⟨0, hq⟩ ε).elim fun c h => ⟨x₀, c, x₃, by simp [h, x₃.det_self]⟩
  · exact (exists_det_eq x₀ ⟨0, hp⟩ ε).elim fun a h =>
      ⟨a, x₂, x₃, by simp [h, x₂.det_self, x₃.det_self]⟩

end Volumes

section Surfaces

variable {L K : Type u} [CommRing K] {d : ℤ} {N : ℕ} {α β γ : OpenBoundary L}
  {X : OpenClosedFamily α.1 β.1 N} {Y : OpenClosedFamily β.1 γ.1 N} {Z : OpenClosedFamily α.1 γ.1 N}
  {i : ExtendedSimplex N → X.carrier → Z.carrier} {j : ExtendedSimplex N → Y.carrier → Z.carrier}

/-- The isomorphism by which sections over composite surfaces are multiplied is the only one that
the Mayer–Vietoris sequence gives. -/
theorem isMayerVietoris_iff (h : OpenClosedFamily.IsComposite X Y Z i j)
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart} :
    IsMayerVietoris (isPairGluing_composite h) (isPairGluing_part h) φ ↔ φ = h.lineEquiv K d := by
  refine ⟨fun H => ?_, fun H => H ▸ isMayerVietoris_composite K d h⟩
  have h' := isPairGluing_part h
  have hk := apply_partMap h'
  obtain ⟨_, _, ⟨z₀⟩, ⟨z₁⟩⟩ := Z.nonempty_res_empty.elim OpenModuli.exists_bases
  obtain ⟨_, _, ⟨x₀⟩, ⟨x₁⟩⟩ := X.nonempty_res_empty.elim OpenModuli.exists_bases
  obtain ⟨_, _, ⟨y₀⟩, ⟨y₁⟩⟩ := Y.nonempty_res_empty.elim OpenModuli.exists_bases
  obtain ⟨v, -⟩ := exists_collarEquiv X.isOpenEmbedding_outgoingMap X.outgoingMap_ne
    X.mem_outgoingPart
  obtain ⟨b, -⟩ := exists_collarEquiv Z.isOpenEmbedding_outgoingMap Z.outgoingMap_ne
    Z.mem_outgoingPart
  have := Module.Finite.of_basis z₀
  have := Module.Finite.of_basis z₁
  have := Module.Finite.equiv v.symm
  have := Module.Free.of_basis z₀
  have := Module.Free.of_basis z₁
  have := Module.Free.of_equiv v.symm
  obtain ⟨p, q, r, e, a₀, c, a₁, hc⟩ := exists_corresponds (injective_toPieces h')
    (exact_toPieces_toPart h' hk) (exact_toPart_fromPart h' hk) (exact_fromPart_toPieces h')
    (exact_toPieces_toPart_one h' hk) (x₀.prod y₀) finSumFinEquiv
    ((x₁.prod y₁).reindex finSumFinEquiv) (.empty _)
  have hb := bijective_map_of_isQuis (isQuis_relRestrict (B := (∅ : Set Z.outgoingPart))
    (isOpenEmbedding_restrictPair (isPairGluing_composite h))
    (surjective_restrictPair (isPairGluing_composite h) (outgoingPart_subset h))
    fun _ => .rfl) 0 two_pos
  have hφ {φ} (H : IsMayerVietoris (K := K) (d := d) (isPairGluing_composite h) h' φ) :=
    H _ _ _ _ _ _ _ _ e a₀ a₁ c (.empty _) x₀ x₁ y₀ y₁
      ((Basis.ofEquivFun b).map (.ofBijective _ hb)) (.ofEquivFun b) hc fun _ => rfl
  exact LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun s' s =>
    linePower.ext_apply _ _ ((hφ H s s').trans (hφ (isMayerVietoris_composite K d h) s s').symm))

end Surfaces

end RefinedNotions.DeterminantSequence

end
