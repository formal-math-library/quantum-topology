/-
The system of discs in the chains of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Associativity
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Closing

/-!
# The contraction of the chains of discs

The chains of discs in the moduli of filling systems contract to the discs with the least filling
system. With the discs that have at most three intervals this gives a system of discs, and so a
functor from the category of open surfaces to the chains of the moduli.

## Main definitions

* `StatementNotions.OpenModuli.Universal.contraction`: the contraction with the small discs.
-/

open CategoryTheory Simplicial ChainFactorization Set DerivedExtension

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open OrientedSimplicialSet OrientedCategory ChainDGCategory DGSymmetricMonoidalCategory
  SurfaceFamily

variable {L : Type u} {T : OrientationTheory L} {K : Type u} [CommRing K] {d : ℤ}
  {a b : List (L × L)}

section Cone

theorem discCone_mem_homDeg {p : ℤ}
    {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b} (hf : f ∈ homDeg _ _ p) :
    discCone T K d a b f ∈ homDeg _ _ (p + 1) :=
  (flagCone _ _ _).chains_mem hf

theorem discCone_mem_discChains
    {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b}
    (hf : f ∈ discChains T K d a b) : discCone T K d a b f ∈ discChains T K d a b :=
  (flagCone _ _ _).chains_mem_partChains hf

theorem discCone_discCone {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b}
    (hf : f ∈ discChains T K d a b) : discCone T K d a b (discCone T K d a b f) = 0 :=
  (flagCone _ _ _).chains_chains hf

/-- The chains of discs contract in positive degrees. -/
theorem d_discCone {x : L × L} {p : ℤ}
    {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence [x]}
    (hf : f ∈ discChains T K d a [x]) (hp : f ∈ homDeg _ _ p) (h : 1 ≤ p) :
    ChainDGCategory.d _ _ (discCone T K d a [x] f) +
      discCone T K d a [x] (ChainDGCategory.d _ _ f) = f :=
  (flagCone _ _ _).boundary_chains (fun {n σ} hσ => by
    obtain ⟨x, -, h, rfl⟩ := hσ
    rw [degree_flagClass, h]
    simp) hf hp h

/-- The contraction of a disc with the least filling system. -/
theorem discCone_vertex {v : FlaggedFamily T (openBoundary a) (openBoundary b) 0 (Fin (0 + 1))}
    (hv : v.IsLeastAt 0) : discCone T K d a b
      (chain K d (flagClass (α := seqBoundary a) (β := seqBoundary b) v)) = 0 := by
  refine ((flagCone _ _ _).chains_chain _).trans (chain_degenerate ?_)
  have h : ((fillingFlags T).hom (seqBoundary a) (seqBoundary b)).simplices.σ 0 (flagClass v) =
      coneClass 0 (flagClass v) := by
    rw [coneClass_flagClass]
    refine (map_flagClass (SimplexCategory.σ 0) _).trans ?_
    obtain ⟨φ, h⟩ := v.cone.exists_isIso_pull_id
    have e : v.pull id (SimplexCategory.σ (n := 0) 0).toOrderHom = v.cone.pull id .id :=
      FlaggedFamily.ext_flag rfl rfl (Fin.cases (hv.flag_eq.trans
        (if_pos hv.simplyConnectedSpace).symm) fun i => congrArg v.flag
          (Subsingleton.elim (α := Fin 1) _ _))
    exact (congrArg flagClass e).trans (flagClass_eq_of_isIso h)
  exact (congrArg (· ∈ _) h).mp (((fillingFlags T).hom _ _).simplices.σ_mem_degenerate _ _)

end Cone

section SmallDiscs

/-- The surfaces of the discs with at most three intervals have only one filling system. -/
theorem isLeastAt_of_isSmall {g : Disc L} (hg : IsSmall g) {x : FlaggedFamily T
    (openBoundary g.source) (openBoundary g.target) 0 (Fin (0 + 1))}
    (hx : SimplyConnectedSpace x.surface.carrier) : x.IsLeastAt 0 := by
  have h : g.source.length + g.target.length ≤ 3 ∧ 0 < g.target.length + g.source.length := by
    rcases g with ⟨P, hP⟩ | p | ⟨p, q⟩ | ⟨p, q⟩
    · obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.1 hg
      exact ⟨le_rfl, three_pos⟩
    all_goals exact ⟨by simp [Disc.source, Disc.target], by simp [Disc.source, Disc.target]⟩
  have : Nonempty (Fin (openBoundary g.source).numOpen ⊕ Fin (openBoundary g.target).numOpen) :=
    ⟨finSumFinEquiv.symm ⟨0, h.2.trans_eq (add_comm _ _)⟩⟩
  exact ⟨hx, ((subset_univ _).trans_eq (leastArcs_eq_univ h.1).symm).antisymm
    (x.isFilling_flag 0).leastArcs_subset⟩

/-- The pairing as a surface whose intervals are numbered along the boundary. -/
theorem exists_isPolygon_pairing (p q : L) :
    ∃ x : FlaggedFamily (orientationTheory L) (openBoundary [(p, q), (q, p)]) (openBoundary []) 0
      (Fin (0 + 1)), x.IsLeastAt 0 ∧ x.surface.IsPolygon sideMark ∧ smallDisc K d (.pairing p q) =
        vertex (X := sequence [(p, q), (q, p)]) (Y := sequence []) x := by
  obtain ⟨x, hx, h⟩ := isVertex_pairing (K := K) (d := d) (fun _ s => s) p q
  refine ⟨x, isLeastAt_of_isSmall (g := .pairing p q) trivial hx.isPolygon.simplyConnectedSpace,
    hx.isPolygon.congr ?_, h⟩
  have key : ∀ (k : Fin 2 ⊕ Fin 0) s (k' : Fin 2 ⊕ Fin 0) s', sideMark k s = sideMark k' s' →
    endMarks (fun i s => s ^^ decide (i ≠ 0)) (fun _ s => s) k s =
      endMarks (fun i s => s ^^ decide (i ≠ 0)) (fun _ s => s) k' s' := by decide
  exact key

/-- The product as a surface whose intervals are numbered along the boundary. -/
theorem exists_isPolygon_mult {P : List L} (hP : P.length = 3) :
    ∃ x : FlaggedFamily (orientationTheory L) (openBoundary (Disc.mult P hP.ge).source)
      (openBoundary (Disc.mult P hP.ge).target) 0 (Fin (0 + 1)), x.IsLeastAt 0 ∧
        x.surface.IsPolygon sideMark ∧ smallDisc K d (.mult P hP.ge) =
          vertex (X := sequence _) (Y := sequence _) x := by
  obtain ⟨x, hx, h⟩ := isVertex_mult (K := K) (d := d) hP hP.ge
  refine ⟨x, isLeastAt_of_isSmall (g := .mult P hP.ge) hP hx.isPolygon.simplyConnectedSpace,
    hx.isPolygon.congr ?_, h⟩
  obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.1 hP
  have key : ∀ (k : Fin 2 ⊕ Fin 1) s,
    sideMark k s = endMarks pathMarks (fun _ s => 2 * s.toNat) k s := by decide
  exact fun k s k' s' h => (key k s).symm.trans (h.trans (key k' s'))

theorem closing_smallDisc_mem {p q : L} (ha : a ≠ []) {f : (sequence a :
      ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶ sequence [(p, q)]}
    (hf : f ∈ discChains _ K d a [(p, q)]) :
    closing (smallDisc K d) f ∈ discChains _ K d (a ++ [(q, p)]) [] := by
  obtain ⟨x, -, hx, h⟩ := exists_isPolygon_pairing (K := K) (d := d) p q
  have := hx.simplyConnectedSpace
  rw [closing_eq]
  refine between_comp_mem_discChains (c := []) ha (.inl (List.cons_ne_nil _ _)) hf ?_
  exact (congrArg (· ∈ discChains _ K d _ _) h).mpr
    (chain_mem_partChains ⟨x, hx, x.surface.degree_of_simplyConnected, rfl⟩)

/-- Closing the outgoing interval of a disc respects contractions up to sign. -/
theorem closing_smallDisc_discCone {p q : L} {f : (sequence a :
      ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶ sequence [(p, q)]}
    (hf : f ∈ discChains _ K d a [(p, q)]) : closing (smallDisc K d) (discCone _ K d _ _ f) =
      d.negOnePow • discCone _ K d _ _ (closing (smallDisc K d) f) := by
  obtain ⟨x, hl, hx, h⟩ := exists_isPolygon_pairing (K := K) (d := d) p q
  have := hx.simplyConnectedSpace
  rw [closing_eq, closing_eq]
  refine (between_discCone_comp (c := []) (e := [(q, p)]) hl (.inr ⟨rfl, rfl, hx⟩) h hf).trans
    ((congrArg (fun m : ℤ => (((d * m).negOnePow : ℤ) : K) • _)
      x.surface.degree_of_simplyConnected).trans ?_)
  rw [show (1 : ℤ) - ((openBoundary []).numOpen : ℕ) = 1 from rfl, mul_one,
    Int.cast_smul_eq_zsmul, ← Units.smul_def]
  rfl

end SmallDiscs

variable (L K d) in
/-- The contraction of the chains of discs, with the discs that have at most three intervals. -/
def contraction : Contraction (fillingFlags (orientationTheory L)) K d where
  chains := discChains _ K d
  cone := discCone _ K d
  small := smallDisc K d
  sign := d.negOnePow
  cone_mem_homDeg := discCone_mem_homDeg
  cone_mem := discCone_mem_discChains
  cone_cone := discCone_discCone
  between_comp_mem ha := between_comp_mem_discChains ha (.inr (List.cons_ne_nil _ _))
  d_cone := d_discCone
  closing_mem ha := closing_smallDisc_mem ha
  closing_cone := closing_smallDisc_discCone
  perm_cone := perm_comp_discCone
  unit_cone {a _ _ _ _} hf := by
    obtain ⟨x, hx, h⟩ := exists_smallDisc_eq (K := K) (d := d) (g := .unit a) trivial
    exact between_comp_discCone (isLeastAt_of_isSmall (g := .unit a) trivial hx) rfl h hf
  small_mem_homDeg _ := smallDisc_mem_homDeg
  d_small _ := d_smallDisc
  small_mem P hP := by
    obtain ⟨x, -, hx, h⟩ := exists_isPolygon_mult (K := K) (d := d) hP
    have := hx.simplyConnectedSpace
    exact (congrArg (· ∈ discChains _ K d _ _) h).mpr
      (chain_mem_partChains ⟨x, hx, x.surface.degree_of_simplyConnected, rfl⟩)
  cone_small P hP := by
    obtain ⟨x, hl, -, h⟩ := exists_isPolygon_mult (K := K) (d := d) hP
    exact (congrArg (discCone _ K d _ _) h).trans (discCone_vertex hl)
  assoc P hP := d_discCone_relationSum hP _
  unit_right := smallDisc_unit_right
  unit_left := smallDisc_unit_left
  pairing_swap := smallDisc_pairing_swap
  zigzag := smallDisc_zigzag
  cyclic := smallDisc_cyclic

end StatementNotions.OpenModuli.Universal

end
