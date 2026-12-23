/-
The classification of non-exceptional closed Seifert manifolds up to homeomorphism.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.BaseIso
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverDegree
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedCoverMap
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedCoverExists
import Canon.Lemmas.NormalSurfaces.SeifertClass.PullbackFibration
import Canon.Lemmas.NormalSurfaces.SeifertClass.Transfer
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Manifold3.SeifertInvariants.Proofs
import Canon.Manifold3.SeifertInvariants.Proofs.FibreCover
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Exists
import Canon.Manifold3.SeifertInvariants.Proofs.Spherical

/-!
# Closed Seifert manifolds up to homeomorphism

Off the six kinds of `Manifold3.SeifertSymbol.IsExceptional` two closed oriented Seifert manifolds
are related by a positive homeomorphism only when their normalised invariants are equal.

## Main results

* `NormalSurfaces.SeifertClass.eq_of_homeomorphPreserves`
-/

open Manifold3
open scoped Manifold

universe u v

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {N : Type v} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
  {o' : Manifold.Orientation (𝓡 3) N} {S' : SeifertFibration N}
  {ε ε' : Bool} {g g' r r' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ} {b b' : ℤ}

/-- **Covers with one base map give one symbol.**  Where the isomorphism of the groups of a
positive homeomorphism descends to the orbifold groups, with the fibre going to the power `s` of
the fibre, the winding of a lift at infinity is the sign on Euler numbers and is `s`. -/
theorem eq_of_markedCovers [ConnectedSpace M]
    [Infinite (OrbifoldGroup ε g α)]
    (P : MarkedCover o S ε g α β b) (P' : MarkedCover o' S' ε' g' α' β' b')
    {f : M ≃ₜ N} (hf : o.HomeomorphPreserves o' f)
    (hT : IsConeTorsion (fun i => (PresentedGroup.of (cone i) : OrbifoldGroup ε g α)) α)
    (hT' : IsConeTorsion (fun j => (PresentedGroup.of (cone j) : OrbifoldGroup ε' g' α')) α')
    (hh' : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε' g' α' β' b'))
    (hg : ε = false → 0 < g) (hg' : ε' = false → 0 < g')
    (hβ : ∀ i, 0 < β i ∧ β i < α i) (hβ' : ∀ j, 0 < β' j ∧ β' j < α' j)
    (hsig : ∀ φ : SeifertGroup ε g α β b ≃* SeifertGroup ε' g' α' β' b',
      ∃ (eQ : OrbifoldGroup ε g α ≃* OrbifoldGroup ε' g' α') (s : ℤˣ),
        (∀ x, eQ (toOrbifold ε g α β b x) = toOrbifold ε' g' α' β' b' (φ x)) ∧
        φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ)) :
    b = b' ∧ ε = ε' ∧ g = g' ∧ Finset.univ.val.map (fun i => (α i, β i)) =
      Finset.univ.val.map fun j => (α' j, β' j) := by
  have : ConnectedSpace N := f.surjective.connectedSpace f.continuous
  obtain ⟨φ, -, hφ⟩ := P.exists_groupMap P' f
  obtain ⟨eQ, s, heQ, hs⟩ := hsig φ
  obtain ⟨H, hproj, hequiv, hshift⟩ := hφ eQ s heQ hs
  obtain ⟨d₀, s₀, hds, L, R, l, hL, hwind, hl, hfibre⟩ := P.toFibreCover.exists_degree
    P'.toFibreCover P.isPositiveAt P'.isPositiveAt hf H hproj P.centre P'.centre
  obtain ⟨d, hd, hε, hg₂, hrest⟩ := exists_degree_invariants hT hT' hh' hg hg' hβ hβ' heQ hs
  choose w hw using fun a : Gen ε g r =>
    PresentedGroup.mk_surjective (orbifoldRels ε' g' α') (eQ (PresentedGroup.of a))
  have hΦ : ∀ u, PresentedGroup.mk (orbifoldRels ε' g' α') (FreeGroup.lift w u) =
      eQ (PresentedGroup.mk _ u) := fun u =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((PresentedGroup.mk _).comp (FreeGroup.lift w))
      (eQ.toMonoidHom.comp (PresentedGroup.mk _)) fun a => by
        simpa [PresentedGroup.of] using hw a) u
  have he := P.eulerNumber_turningTotal_comp P' H.continuous eQ hequiv
    (orbifoldSign_baseEquiv heQ hs hh') hL hwind (FreeGroup.lift w)
    (fun a => by rw [hΦ]; rfl) fun i => zero_lt_two.trans_le (hT.two_le i)
  have h₁ := hd _ hΦ _ P'.isEquivariant_turningTotal
  rw [P'.eulerNumber_turningTotal] at h₁
  have hd₀ : ((d : ℤ) : ℚ) = d₀ := by
    rw [Function.comp_def] at he
    rw [he] at h₁
    linarith
  have hsd : s * d = 1 := Units.ext (by
    rw [Units.val_mul, Units.val_one, show (d : ℤ) = d₀ by exact_mod_cast hd₀,
      ← hshift s₀ l hl hfibre, mul_comm, hds])
  exact ⟨(hrest hsd).1, hε, hg₂, (hrest hsd).2.1⟩

end NormalSurfaces.SeifertClass

namespace NormalSurfaces.SeifertClass

open Finset

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) 1 N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {o' : Manifold.Orientation (𝓡 3) N} {S' : SeifertFibration N}

/-- The spherical case, with the presentations put in. -/
theorem eq_of_baseChar_pos {I I' : SeifertSymbol} (hI : I.IsNormalised) (hX : ¬ I.IsExceptional)
    (hS : S.HasInvariants o I) (hI' : I'.IsNormalised) (hX' : ¬ I'.IsExceptional)
    (hS' : S'.HasInvariants o' I') (hchar : 0 < baseChar I) {f : M ≃ₜ N}
    (hf : o.HomeomorphPreserves o' f) : I = I' := by
  refine eq_of_spherical_of_mulEquiv hI hS hX hI' hS' hX' hchar hf (fun p J hJ hSJ => ?_) ?_
  · obtain ⟨r, α, β, hp, ⟨P⟩⟩ := exists_markedPresentation hSJ
    exact ⟨P.basePoint, r, α, β, hp, ⟨P.presentation⟩⟩
  · obtain ⟨r, α, β, hp, ⟨P⟩⟩ := exists_markedPresentation hS'
    exact ⟨P.basePoint, r, α, β, hp, ⟨P.presentation⟩⟩

omit [T2Space M] [T2Space N] in
/-- **The case of infinite orbifold groups.** -/
theorem eq_of_baseChar_nonpos {I I' : SeifertSymbol} (hI : I.IsNormalised) (hX : ¬ I.IsExceptional)
    (hS : S.HasInvariants o I) (hI' : I'.IsNormalised) (hX' : ¬ I'.IsExceptional)
    (hS' : S'.HasInvariants o' I') (hchar : baseChar I ≤ 0) (hchar' : baseChar I' ≤ 0)
    {f : M ≃ₜ N} (hf : o.HomeomorphPreserves o' f) : I = I' := by
  have hg := genus_ne_zero_of_hasInvariants hS
  have hg' := genus_ne_zero_of_hasInvariants hS'
  obtain ⟨r, α, β, hp, ⟨P₀⟩⟩ := exists_markedPresentation hS
  obtain ⟨r', α', β', hp', ⟨P₀'⟩⟩ := exists_markedPresentation hS'
  have := infinite_orbifoldGroup_of_symbol hI hX hg hp hchar
  have := infinite_orbifoldGroup_of_symbol hI' hX' hg' hp' hchar'
  have hord := orderOf_orbifold_cone_of_symbol hI hX hg hp
  have hord' := orderOf_orbifold_cone_of_symbol hI' hX' hg' hp'
  obtain ⟨P⟩ := exists_markedCover P₀ (fun i => by
    have := two_le_of_pairs hI hp i; omega) hord
  obtain ⟨P'⟩ := exists_markedCover P₀' (fun j => by
    have := two_le_of_pairs hI' hp' j; omega) hord'
  have htwo := two_le_of_pairs hI hp
  have htwo' := two_le_of_pairs hI' hp'
  have hT := isConeTorsion_orbifoldGroup htwo hord
  have hT' := isConeTorsion_orbifoldGroup htwo' hord'
  have hh' := not_isOfFinOrder_fibre (β := β') (b := I'.b) (fun j => by
    have := htwo' j; omega) hord'
  have hβ : ∀ i, 0 < β i ∧ β i < α i := fun i => by
    obtain ⟨h0, h1, -⟩ := hI (α i, β i) (hp ▸ Multiset.mem_map_of_mem _ (mem_univ_val i))
    exact ⟨h0, h1⟩
  have hβ' : ∀ j, 0 < β' j ∧ β' j < α' j := fun j => by
    obtain ⟨h0, h1, -⟩ := hI' (α' j, β' j) (hp' ▸ Multiset.mem_map_of_mem _ (mem_univ_val j))
    exact ⟨h0, h1⟩
  by_cases hne : I = I'
  · exact hne
  suffices h : I.b = I'.b ∧ I.orientableBase = I'.orientableBase ∧ I.genus = I'.genus ∧
      univ.val.map (fun i => (α i, β i)) = univ.val.map fun j => (α' j, β' j) by
    obtain ⟨hb, hε, hgg, hpairs⟩ := h
    rw [← hp, ← hp'] at hpairs
    rcases I with ⟨b₁, ε₁, g₁, p₁⟩
    rcases I' with ⟨b₂, ε₂, g₂, p₂⟩
    simp_all
  refine eq_of_markedCovers P P' (homeomorphPreserves_neg_iff.2 hf) hT hT' hh'
    (fun h => Nat.pos_of_ne_zero (hg h)) (fun h => Nat.pos_of_ne_zero (hg' h)) hβ hβ' fun φ => ?_
  exact (eq_or_exists_baseEquiv hI hX hI' hX' hg hg' hchar hchar' hp hp' φ).resolve_left hne

/-- **Non-exceptional normalised invariants are kept by positive homeomorphisms.** -/
theorem eq_of_homeomorphPreserves {I I' : SeifertSymbol} (hI : I.IsNormalised)
    (hS : S.HasInvariants o I) (hI' : I'.IsNormalised) (hS' : S'.HasInvariants o' I')
    (hX : ¬ HasExceptionalSymbol o) {f : M ≃ₜ N} (hf : o.HomeomorphPreserves o' f) : I = I' := by
  have hsymm : o'.HomeomorphPreserves o f.symm :=
    hf.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint
  have hXI := not_isExceptional_of_not_hasExceptionalSymbol hX hI hS
  obtain ⟨T, hT⟩ := exists_fibration_comap f S'
  have hTinv : T.HasInvariants o I' :=
    hS'.of_homeomorph f.symm (fun x y => by simp [hT]) hsymm
  have hXI' := not_isExceptional_of_not_hasExceptionalSymbol hX hI' hTinv
  rcases le_or_gt (baseChar I) 0 with h | h
  · rcases le_or_gt (baseChar I') 0 with h' | h'
    · exact eq_of_baseChar_nonpos hI hXI hS hI' hXI' hS' h h' hf
    · exact (eq_of_baseChar_pos hI' hXI' hS' hI hXI hS h' hsymm).symm
  · exact eq_of_baseChar_pos hI hXI hS hI' hXI' hS' h hf

end NormalSurfaces.SeifertClass
