/-
Uniqueness of Seifert fibrations over triangles with Euler number zero.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.Triangle.Haken
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.Triangle.Values
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold3.SeifertIsotopy.Triangle.CoverLift
import Canon.Lemmas.Manifold3.SeifertIsotopy.Triangle.Symmetry
import Canon.Lemmas.Manifold3.SeifertIsotopy.TriangleRigidity
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverIrreducible
import Canon.Manifold3.SeifertInvariants.Proofs.FibreCover
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.FibrePreserving
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.FibreSubgroup

/-!
# Triangles with Euler number zero

Over a triangle with Euler number zero the manifold is Haken, so a homeomorphism is known up to
isotopy by its map of the fundamental group, and that by a permutation of the cone points keeping
the pairs and a sign. The symmetries of the base have pairwise different values, as many as there
can be, so every positive homeomorphism is isotopic to one of them and keeps the fibration up to
isotopy.

## Main results

* `Manifold3.SeifertIsotopy.isotopicTo_of_triangle`
-/

open Set NormalSurfaces.SeifertClass
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {α : Fin 3 → ℕ} {β : Fin 3 → ℤ} {b : ℤ}

/-- The Euler number of a triangle, cleared of denominators. -/
theorem euler_mul_eq_zero (hα : ∀ i, α i ≠ 0) (he : (b : ℚ) + ∑ i, (β i : ℚ) / α i = 0) :
    b * (α 0 * α 1 * α 2) + β 0 * (α 1 * α 2) + β 1 * (α 0 * α 2) + β 2 * (α 0 * α 1) = 0 := by
  rw [Fin.sum_univ_three] at he
  have h0 : (α 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hα 0)
  have h1 : (α 1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hα 1)
  have h2 : (α 2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hα 2)
  field_simp at he
  exact_mod_cast (by linear_combination he :
    (b : ℚ) * (α 0 * α 1 * α 2) + β 0 * (α 1 * α 2) + β 1 * (α 0 * α 2) + β 2 * (α 0 * α 1) = 0)

/-- A normalised triangle with Euler number zero is Euclidean or hyperbolic. -/
theorem triangle_sum_le (hβ : ∀ i, 0 < β i ∧ β i < α i)
    (he : b * (α 0 * α 1 * α 2) + β 0 * (α 1 * α 2) + β 1 * (α 0 * α 2) + β 2 * (α 0 * α 1) = 0) :
    α 1 * α 2 + α 0 * α 2 + α 0 * α 1 ≤ α 0 * α 1 * α 2 := by
  have hp : ∀ i j, 0 < (α i * α j : ℤ) := fun i j => by
    have := hβ i; have := hβ j; exact mul_pos (by omega) (by omega)
  have hN : 0 < (α 0 * α 1 * α 2 : ℤ) := mul_pos (hp 0 1) (by have := hβ 2; omega)
  have l0 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ β 0 by have := hβ 0; omega) (hp 1 2).le
  have l1 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ β 1 by have := hβ 1; omega) (hp 0 2).le
  have l2 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ β 2 by have := hβ 2; omega) (hp 0 1).le
  have u0 := mul_le_mul_of_nonneg_right (show β 0 + 1 ≤ α 0 by have := hβ 0; omega) (hp 1 2).le
  have u1 := mul_le_mul_of_nonneg_right (show β 1 + 1 ≤ α 1 by have := hβ 1; omega) (hp 0 2).le
  have u2 := mul_le_mul_of_nonneg_right (show β 2 + 1 ≤ α 2 by have := hβ 2; omega) (hp 0 1).le
  have h12 := hp 1 2; have h02 := hp 0 2; have h01 := hp 0 1
  have hb0 : b < 0 := by nlinarith
  have hb3 : -3 < b := by nlinarith
  have key : (α 1 * α 2 + α 0 * α 2 + α 0 * α 1 : ℤ) ≤ α 0 * α 1 * α 2 := by
    obtain rfl | rfl : b = -1 ∨ b = -2 := by omega
    all_goals linarith
  exact_mod_cast key

/-- The group of a triangle with Euler number zero maps onto an infinite cyclic group. -/
theorem exists_hom_ne_one (hα : ∀ i, α i ≠ 0)
    (he : b * (α 0 * α 1 * α 2) + β 0 * (α 1 * α 2) + β 1 * (α 0 * α 2) + β 2 * (α 0 * α 1) = 0) :
    ∃ ψ : SeifertGroup true 0 α β b →* Multiplicative ℤ, ψ ≠ 1 := by
  let v : Fin 3 → ℤ := ![-β 0 * (α 1 * α 2), -β 1 * (α 0 * α 2), -β 2 * (α 0 * α 1)]
  let f : Option (Gen true 0 3) → Multiplicative ℤ := fun a =>
    Multiplicative.ofAdd (a.elim (α 0 * α 1 * α 2 : ℤ) (Sum.elim v 0))
  have hf : ∀ w ∈ seifertRels true 0 α β b, FreeGroup.lift f w = 1 := by
    rintro w (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
    · rcases a with i | p
      · apply Multiplicative.toAdd.injective
        simp [fibreGen, baseSign, f]
      · exact p.1.elim0
    · apply Multiplicative.toAdd.injective
      simp [baseWord, surfaceWord, List.finRange_succ, liftWord, fibreGen, f, v]
      linarith
    · apply Multiplicative.toAdd.injective
      fin_cases i <;> simp [coneWord, liftWord, fibreGen, f, v] <;> ring
  refine ⟨PresentedGroup.toGroup hf, fun h => ?_⟩
  have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h (PresentedGroup.of none))
  rw [PresentedGroup.toGroup.of] at h1
  simp [f, hα] at h1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}

/-- **Every positive homeomorphism is isotopic to a symmetry.** -/
theorem exists_isotopic_fibrewise {I : SeifertSymbol} (hX : ¬ HasExceptionalSymbol o)
    (hI : I.IsNormalised) (hS : S.HasInvariants o I) (hJe : ¬ I.IsIsotopyExcluded)
    (ho : I.orientableBase = true) (hg : I.genus = 0) (hc : Multiset.card I.pairs = 3)
    (hs : ¬ I.IsSmallBase) {f : M ≃ₜ M} (hf : o.HomeomorphPreserves o f) :
    ∃ g : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ f g ∧
      ∀ x y, S.fibres x y ↔ S.fibres (g x) (g y) := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have hXI := not_isExceptional_of_not_hasExceptionalSymbol hX hI hS
  have he : I.eulerSum = 0 := by_contra fun h => hs ⟨ho, hg, hc, h⟩
  obtain ⟨b₀, ε, g₀, pairs⟩ := I
  obtain rfl : ε = true := ho
  obtain rfl : g₀ = 0 := hg
  obtain ⟨r, α, β, hp, ⟨P₀⟩⟩ := exists_markedPresentation hS
  dsimp only at hp hc P₀
  obtain rfl : r = 3 := by simpa [hp] using hc
  have hg0 := genus_ne_zero_of_hasInvariants hS
  have := SeifertSymbol.infinite_orbifoldGroup_of_large hI hg0 hJe hs hp
  dsimp only at this
  have hord := orderOf_orbifold_cone_of_symbol hI hXI hg0 hp
  have htwo := two_le_of_pairs hI hp
  have hα : ∀ i, α i ≠ 0 := fun i => by have := htwo i; omega
  have hβ : ∀ i, 0 < β i ∧ β i < α i := fun i => by
    obtain ⟨h0, h1, -⟩ := hI (α i, β i) (hp ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
    exact ⟨h0, h1⟩
  have heuler : b₀ * (α 0 * α 1 * α 2) + β 0 * (α 1 * α 2) + β 1 * (α 0 * α 2) +
      β 2 * (α 0 * α 1) = 0 := by
    refine euler_mul_eq_zero hα ?_
    simpa [SeifertSymbol.eulerSum, hp, Finset.sum] using he
  have hQ := fun t => eq_one_of_normal_zpowers_of_not_isExceptional hI hXI hg0
    (fun h => by simp at h) hp hord (t := t)
  have hT := isConeTorsion_orbifoldGroup htwo hord
  have hh := not_isOfFinOrder_fibre (β := β) (b := b₀) hα hord
  have := countable_orbifoldGroup true 0 α
  -- the marked cover, a cover of the subgroup of the fibre
  obtain ⟨C, a₀, ha₀, hpos, hlift, γ, hγ, hdγ⟩ := exists_fibreCover P₀ hα hord
  obtain ⟨P, rfl⟩ := exists_markedCover_of_fibreCover P₀ C hpos ha₀
    (fun γ Γ hc hp h0 => by rw [map_inv]; exact hlift γ ⟨Γ, hc⟩ h0 hp) ⟨γ, hγ, hdγ⟩
  have hπ : IsFibreCovering S P.toFibreCover.projMap :=
    P.toFibreCover.isFibreCovering hM ha₀ P₀.isFibreClass_fibre
      (fun h => hh (by simpa using P₀.presentation.symm.toMonoidHom.isOfFinOrder h)) γ hγ hdγ
  -- homeomorphisms of one value are isotopic
  obtain ⟨ψ, hψ⟩ := exists_hom_ne_one hα heuler
  have hrigid := exists_inner_of_forall_isConj_cone htwo (triangle_sum_le hβ heuler)
  have hiso : ∀ {f g : M ≃ₜ M} {σ s}, HasValue P f σ s → HasValue P g σ s →
      Homeomorph.IsotopicThrough ⊤ (f.trans g.symm) 1 := fun hf hg =>
    isotopicThrough_one_of_induces_id o P.toFibreCover.isIrreducible
      (ψ.comp P.presentation.symm.toMonoidHom)
      (fun h => hψ (MonoidHom.ext fun x => by
        simpa using DFunLike.congr_fun h (P.presentation x)))
      (induces_id_of_hasValue P hh hα hrigid hf hg)
  -- the symmetries
  obtain ⟨α', β', c, hp', hcinj, htube, hperm, ρ, hρ, hρfib, hρc, p, φ, j, hj, hρj⟩ :=
    exists_symmetries hS rfl rfl hc
  obtain ⟨e, he'⟩ := Multiset.exists_equiv_of_map_univ_eq (hp'.symm.trans hp)
  let Sym := {π : Equiv.Perm (Fin 3) // ∀ i, α' (π i) = α' i ∧ β' (π i) = β' i}
  let Val := {σ : Equiv.Perm (Fin 3) // ∀ i, α (σ i) = α i ∧ β (σ i) = β i}
  choose G hG hGfib hGc using fun π : Sym => hperm π π.2
  let F : Sym × Bool → M ≃ₜ M := fun a => bif a.2 then ρ.trans (G a.1) else G a.1
  have hF : ∀ a, (-o).HomeomorphPreserves (-o) (F a) := by
    rintro ⟨π, _ | _⟩ <;> refine homeomorphPreserves_neg_iff.2 ?_
    · exact hG π
    · exact hρ.trans_of_isInteriorPoint (hG π) fun _ _ => BoundarylessManifold.isInteriorPoint
  have hFfib : ∀ a x y, S.fibres x y ↔ S.fibres (F a x) (F a y) := by
    rintro ⟨π, _ | _⟩ x y
    · exact hGfib π x y
    · exact (hρfib x y).trans (hGfib π _ _)
  have hFc : ∀ a i x, S.fibreMk x = c i → S.fibreMk (F a x) = c (a.1.1 i) := by
    rintro ⟨π, _ | _⟩ i x hx
    · exact hGc π i x hx
    · exact hGc π i _ (hρc i x hx)
  choose σ s hσ hV using fun a => exists_hasValue P hT hQ hh hβ (hF a)
  have hinj : Function.Injective fun a => ((⟨σ a, hσ a⟩ : Val), s a) := by
    intro a a' h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    have hu := (hF a).trans_of_isInteriorPoint ((hF a').symm_of_isInteriorPoint
      fun _ _ => BoundarylessManifold.isInteriorPoint)
      fun _ _ => BoundarylessManifold.isInteriorPoint
    have hufib : ∀ x y, S.fibres x y ↔
        S.fibres ((F a).trans (F a').symm x) ((F a).trans (F a').symm y) := fun x y => by
      rw [hFfib a' ((F a).trans (F a').symm x), hFfib a x]
      simp
    obtain ⟨H, hproj, hcomm, -⟩ := exists_commuting_lift P
      (fun i => (Nat.pos_of_ne_zero (hα i))) hu
      (induces_id_of_hasValue P hh hα hrigid (hV a) (by rw [h.1, h.2]; exact hV a'))
    have hπeq : a.1 = a'.1 := Subtype.ext (Equiv.ext fun i => hcinj (by
      obtain ⟨q, φi, ji, hαi, hji, hji0⟩ := htube i
      obtain ⟨x, hx⟩ := S.fibreMk_surjective (c i)
      have hk := FibreCover.fibreMk_map_centre hπ hji hαi hufib hproj hcomm (hx.trans hji0.symm)
      have h1 := hFc a' i _ (hk.trans hji0)
      rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, hFc a i x hx] at h1
      exact h1))
    obtain ⟨π, t⟩ := a
    obtain ⟨π', t'⟩ := a'
    obtain rfl : π = π' := hπeq
    have hkey : HasValue P (F (π, true)) (σ (π, false)) (s (π, false)) → False := fun hh' => by
      obtain ⟨H, hproj, hcomm, hwind⟩ := exists_commuting_lift P
        (fun i => (Nat.pos_of_ne_zero (hα i))) (u := ρ) (homeomorphPreserves_neg_iff.2 hρ)
        (by
          have hρe : (F (π, true)).trans (F (π, false)).symm = ρ :=
            Homeomorph.ext fun x => (G π).symm_apply_apply _
          have h := induces_id_of_hasValue P hh hα hrigid hh' (hV (π, false))
          rwa [hρe] at h)
      obtain ⟨q, φi, ji, hαi, -⟩ := htube 0
      exact FibreCover.not_eventually_conj hπ hj hαi hρfib hproj hcomm hwind
        (Filter.Eventually.of_forall hρj)
    rcases t with _ | _ <;> rcases t' with _ | _
    · rfl
    · exact (hkey (by rw [h.1, h.2]; exact hV (π, true))).elim
    · exact (hkey (by rw [← h.1, ← h.2]; exact hV (π, true))).elim
    · rfl
  have hcard : Nat.card (Sym × Bool) = Nat.card (Val × ℤˣ) := by
    have hpair : ∀ i, α (e i) = α' i ∧ β (e i) = β' i := fun i => by simpa using he' i
    rw [Nat.card_prod, Nat.card_prod, Nat.card_congr (Equiv.subtypeEquiv e.permCongr fun π =>
      ⟨fun h i => ?_, fun h i => ?_⟩ : Sym ≃ Val)]
    · rw [Nat.card_eq_fintype_card (α := Bool), Nat.card_eq_fintype_card (α := ℤˣ),
        Fintype.card_bool, Fintype.card_units_int]
    · obtain ⟨i, rfl⟩ := e.surjective i
      simpa [hpair] using h i
    · simpa [hpair] using h (e i)
  obtain ⟨σf, sf, hσf, hvf⟩ := exists_hasValue P hT hQ hh hβ
    (homeomorphPreserves_neg_iff.2 hf)
  obtain ⟨a, ha⟩ := (hinj.bijective_of_nat_card_le hcard.ge).2 (⟨σf, hσf⟩, sf)
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at ha
  refine ⟨F a, ?_, hFfib a⟩
  have h := (Homeomorph.IsotopicThrough.refl (G := ⊤) (f := F a) (Subgroup.mem_top _)).mul
    (hiso hvf (by rw [← ha.1, ← ha.2]; exact hV a))
  rw [mul_one] at h
  convert h using 1
  ext x
  exact ((F a).apply_symm_apply _).symm

/-- **Uniqueness over triangles with Euler number zero.** -/
theorem isotopicTo_of_triangle (hX : ¬ HasExceptionalSymbol o) (S S' : SeifertFibration M)
    {J : SeifertSymbol} (hJ : J.IsNormalised) (hS : S.HasInvariants o J)
    (hJe : ¬ J.IsIsotopyExcluded) (ht : IsTriangle J) (hs : ¬ J.IsSmallBase) :
    S.IsotopicTo S' :=
  SeifertFibration.isotopicTo_of_forall_isotopic_fibrewise hX S S' fun _ hf =>
    exists_isotopic_fibrewise hX hJ hS hJe ht.1 ht.2.1 ht.2.2 hs hf

end Manifold3.SeifertIsotopy
