/-
The determinant lines of a family of surfaces and of its cohomology relative to collars.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Finiteness
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Coordinates
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.OutgoingCollars
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TripleProduct
import Canon.StatementNotions.OpenModuli.DetLine

/-!
# Absolute and relative determinant lines

The determinant line of a family of surfaces is isomorphic to the line of its cohomology relative to
the outgoing open collars, by the exact sequence of this pair.

## Main definitions

* `StatementNotions.OpenModuli.AdaptedBases`: bases that are adapted to the exact sequence of a pair.

## Main statements

* `StatementNotions.OpenModuli.OpenClosedFamily.exists_relativeEquiv`
* `StatementNotions.OpenModuli.OpenClosedFamily.eulerChar_eq`
* `StatementNotions.OpenModuli.surfaceLine.IsRelative.pull`
-/

open AlgebraicTopology ChainFactorization DetCohomology Function Module Set Topology

universe u v w

noncomputable section

namespace StatementNotions.OpenModuli

theorem PairOrientation.apply_eq {S : Type u} [TopologicalSpace S] {A : Set S}
    (o : PairOrientation A) {m n : ℕ} (b b' : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ A 0))
    (c c' : Basis (Fin n) ℤ (relativeCohomology ℤ S ℤ A 1)) :
    o.1 m n b' c' = (b.isUnit_det b').unit * (c.isUnit_det c').unit * o.1 m n b c :=
  Units.ext (o.2 m n b b' c c')

/-- Bases that are adapted to the exact sequence
`0 → H⁰(S, A) → H⁰(S) → H⁰(A) → H¹(S, A) → H¹(S) → 0`. -/
structure AdaptedBases {S : Type u} [TopologicalSpace S] (A : Set S) (p q r u : ℕ) where
  /-- The basis of `H⁰(S, A)`. -/
  relZero : Basis (Fin p) ℤ (relativeCohomology ℤ S ℤ A 0)
  /-- The basis of `H¹(S, A)`. -/
  relOne : Basis (Fin (r + u)) ℤ (relativeCohomology ℤ S ℤ A 1)
  /-- The basis of `H⁰(A)`. -/
  part : Basis (Fin (r + q)) ℤ (relativeCohomology ℤ A ℤ ∅ 0)
  /-- The basis of `H⁰(S)`. -/
  zero : Basis (Fin (p + q)) ℤ (relativeCohomology ℤ S ℤ ∅ 0)
  /-- The basis of `H¹(S)`. -/
  one : Basis (Fin u) ℤ (relativeCohomology ℤ S ℤ ∅ 1)
  map_relZero i : relativeCohomology.map ℤ ℤ 0 (.id S) (mapsTo_empty _ A) (relZero i) =
    zero (i.castAdd q)
  map_zero (i : Fin q) : relativeCohomology.map ℤ ℤ 0 ((ContinuousMap.id S).restrict A)
    (mapsTo_empty _ ∅) (zero (i.natAdd p)) = part (i.natAdd r)
  connecting_part (i : Fin r) : relativeCohomology.connecting ℤ ℤ A ∅ 0 (part (i.castAdd q)) =
    relOne (i.castAdd u)
  map_relOne (i : Fin u) : relativeCohomology.map ℤ ℤ 1 (.id S) (mapsTo_empty _ A)
    (relOne (i.natAdd r)) = one i

section Independence

variable {K : Type v} [CommRing K] {d : ℤ} {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {j : C(Y, Z)} {p q r u : ℕ}

/-- The changes of adapted bases have the same determinants. -/
theorem AdaptedBases.unit_det_eq (h : IsShortExact (tripleLeft ∅ j) (tripleRight ∅ j))
    (P : Orientation (relCoboundary (∅ ∪ range j)))
    (P' : Orientation (relCoboundary (Subtype.val ⁻¹' ∅ : Set ↥(∅ ∪ range j))))
    (w : Basis (Fin 0) ℤ (relativeCohomology ℤ ↥(∅ ∪ range j) ℤ (Subtype.val ⁻¹' ∅) 1))
    (b b' : AdaptedBases (∅ ∪ range j) p q r u) :
    (b.zero.isUnit_det b'.zero).unit * (b.part.isUnit_det b'.part).unit *
      (b.one.isUnit_det b'.one).unit =
        (b.relZero.isUnit_det b'.relZero).unit * (b.relOne.isUnit_det b'.relOne).unit := by
  obtain ⟨Q, hQ⟩ := Orientation.exists_isProduct h P P'
  have key : ∀ b : AdaptedBases (∅ ∪ range j) p q r u, Q.toPair.1 _ _ b.zero b.one =
      (-1) ^ (u * (q + 0)) * P.toPair.1 _ _ b.relZero b.relOne * P'.toPair.1 _ _ b.part w :=
    fun b => toPair_eq_of_isProduct h hQ b.map_relZero b.map_zero b.connecting_part b.map_relOne
      fun i => i.elim0
  have h₁ := key b
  have h₂ := key b'
  rw [Q.toPair.apply_eq b.zero b'.zero b.one b'.one,
    P.toPair.apply_eq b.relZero b'.relZero b.relOne, P'.toPair.apply_eq b.part b'.part w w, h₁,
    unit_det_self, mul_one] at h₂
  have h₃ := mul_right_cancel (h₂.trans (by ac_rfl : _ = (b.relZero.isUnit_det b'.relZero).unit *
    (b.relOne.isUnit_det b'.relOne).unit * (b.part.isUnit_det b'.part).unit * _))
  rw [mul_right_comm, h₃, mul_assoc, Int.units_mul_self, mul_one]

theorem surfaceLine.isRelative_iff {S : Type u} [TopologicalSpace S] {A : Set S}
    {s : surfaceLine K d A} {t : pairLine K d A} : surfaceLine.IsRelative s t ↔
      ∃ p q r u, ∃ b : AdaptedBases A p q r u,
        s.1 _ _ ((b.zero.prod b.part).reindex finSumFinEquiv) b.one =
          t.1 _ _ b.relZero b.relOne := by
  constructor
  · intro h
    obtain ⟨p, q, r, u, x, x', y, z, z', h₁, h₂, h₃, h₄, h⟩ := h
    exact ⟨p, q, r, u, ⟨x, x', y, z, z', h₁, h₂, h₃, h₄⟩, h⟩
  · intro h
    obtain ⟨p, q, r, u, b, h⟩ := h
    exact ⟨p, q, r, u, b.relZero, b.relOne, b.part, b.zero, b.one, b.map_relZero, b.map_zero,
      b.connecting_part, b.map_relOne, h⟩

/-- The coordinates of corresponding elements agree at all adapted bases. -/
theorem AdaptedBases.isRelative_iff (h : IsShortExact (tripleLeft ∅ j) (tripleRight ∅ j))
    (P : Orientation (relCoboundary (∅ ∪ range j)))
    (P' : Orientation (relCoboundary (Subtype.val ⁻¹' ∅ : Set ↥(∅ ∪ range j))))
    (w : Basis (Fin 0) ℤ (relativeCohomology ℤ ↥(∅ ∪ range j) ℤ (Subtype.val ⁻¹' ∅) 1))
    (b : AdaptedBases (∅ ∪ range j) p q r u) {s : surfaceLine K d (∅ ∪ range j)}
    {t : pairLine K d (∅ ∪ range j)} : surfaceLine.IsRelative s t ↔
      s.1 _ _ ((b.zero.prod b.part).reindex finSumFinEquiv) b.one = t.1 _ _ b.relZero b.relOne := by
  refine surfaceLine.isRelative_iff.trans ⟨fun ⟨p', q', r', u', b', h'⟩ => ?_, fun h =>
    ⟨p, q, r, u, b, h⟩⟩
  have h₀ := Fin.equiv_iff_eq.1 ⟨b'.relZero.indexEquiv b.relZero⟩
  have h₁ := Fin.equiv_iff_eq.1 ⟨b'.one.indexEquiv b.one⟩
  have h₂ := Fin.equiv_iff_eq.1 ⟨b'.zero.indexEquiv b.zero⟩
  have h₃ := Fin.equiv_iff_eq.1 ⟨b'.relOne.indexEquiv b.relOne⟩
  obtain rfl := h₀
  obtain rfl := h₁
  obtain rfl := Nat.add_left_cancel h₂
  obtain rfl := Nat.add_right_cancel h₃
  rw [s.2 _ _ _ ((b.zero.prod b.part).reindex finSumFinEquiv) _ b.one,
    t.2 _ _ _ b.relZero _ b.relOne, h', unit_det_prod, b'.unit_det_eq h P P' w b]

theorem exists_adaptedBases (h : IsShortExact (tripleLeft ∅ j) (tripleRight ∅ j))
    (aP : Res (relCoboundary (∅ ∪ range j)))
    (aP' : Res (relCoboundary (Subtype.val ⁻¹' ∅ : Set ↥(∅ ∪ range j))))
    (aQ : Res (relCoboundary (∅ : Set Z)))
    (w : Basis (Fin 0) ℤ (relativeCohomology ℤ ↥(∅ ∪ range j) ℤ (Subtype.val ⁻¹' ∅) 1)) :
    ∃ p q r u, Nonempty (AdaptedBases (∅ ∪ range j) p q r u) := by
  have hb := exists_bases_of_triple h aP aP' aQ
  obtain ⟨p, q, r, u, e, x, x', y, y', z, z', h₁, h₂, h₃, h₄, -⟩ := hb
  obtain rfl := Fin.equiv_iff_eq.1 ⟨y'.indexEquiv w⟩
  exact ⟨p, q, r, u, ⟨⟨x, x', y, z, z', h₁, h₂, h₃, h₄⟩⟩⟩

variable (K d) in
theorem exists_relativeEquiv_of_isShortExact (h : IsShortExact (tripleLeft ∅ j) (tripleRight ∅ j))
    (P : Orientation (relCoboundary (∅ ∪ range j)))
    (P' : Orientation (relCoboundary (Subtype.val ⁻¹' ∅ : Set ↥(∅ ∪ range j))))
    (w : Basis (Fin 0) ℤ (relativeCohomology ℤ ↥(∅ ∪ range j) ℤ (Subtype.val ⁻¹' ∅) 1)) :
    ∃ e : surfaceLine K d (∅ ∪ range j) ≃ₗ[K] pairLine K d (∅ ∪ range j),
      ∀ s t, surfaceLine.IsRelative s t ↔ e s = t := by
  have hb := exists_adaptedBases h P.nonempty_res.some P'.nonempty_res.some
    (Orientation.exists_isProduct h P P').choose.nonempty_res.some w
  obtain ⟨p, q, r, u, ⟨b⟩⟩ := hb
  have hf := linePower.exists_coordEquiv K d ((b.zero.prod b.part).reindex finSumFinEquiv) b.one
  have hg := linePower.exists_coordEquiv K d b.relZero b.relOne
  obtain ⟨f, hf⟩ := hf
  obtain ⟨g, hg⟩ := hg
  exact ⟨f.trans g.symm, fun s t => (b.isRelative_iff h P P' w).trans
    ((iff_of_eq (congrArg₂ Eq (hf s) (hg t))).symm.trans (g.symm_apply_eq).symm)⟩

end Independence

section Pull

variable {K : Type v} [CommRing K] {d : ℤ} {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
  {A : Set S} {B : Set T} {p q r u : ℕ}

theorem map_map_eq {S T S' T' : Type u} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace S'] [TopologicalSpace T'] {A : Set S} {B : Set T} {A' : Set S'} {B' : Set T'}
    {i : C(S, S')} {f : C(S', T')} {f' : C(S, T)} {j : C(T, T')} (hi : MapsTo i A A')
    (hf : MapsTo f A' B') (hf' : MapsTo f' A B) (hj : MapsTo j B B') (e : f.comp i = j.comp f')
    {n : ℕ} (c : relativeCohomology ℤ T' ℤ B' n) : relativeCohomology.map ℤ ℤ n i hi
      (relativeCohomology.map ℤ ℤ n f hf c) =
        relativeCohomology.map ℤ ℤ n f' hf' (relativeCohomology.map ℤ ℤ n j hj c) := by
  rw [relativeCohomology.map_map ℤ ℤ n f i hf hi c (hf.comp hi),
    relativeCohomology.map_map ℤ ℤ n j f' hj hf' c (hj.comp hf')]
  exact LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ n _ _ e) c

/-- The adapted bases that a map of pairs gives. -/
def AdaptedBases.map (b : AdaptedBases B p q r u) {f : C(S, T)} {h : MapsTo f A B}
    (hf : IsLineIso f h) (hf' : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h)) :
    AdaptedBases A p q r u where
  relZero := b.relZero.map (LinearEquiv.ofBijective _ (hf' 0 two_pos))
  relOne := b.relOne.map (LinearEquiv.ofBijective _ (hf' 1 one_lt_two))
  part := b.part.map (LinearEquiv.ofBijective _ hf.2)
  zero := b.zero.map (LinearEquiv.ofBijective _ (hf.1 0 two_pos))
  one := b.one.map (LinearEquiv.ofBijective _ (hf.1 1 one_lt_two))
  map_relZero i := by
    rw [Basis.map_apply, Basis.map_apply]
    exact (map_map_eq (i := .id S) (f := f) (f' := f) (j := .id T) (mapsTo_empty _ _) h
      (mapsTo_empty _ _) (mapsTo_empty _ _) rfl (b.relZero i)).trans
        (congrArg _ (b.map_relZero i))
  map_zero i := by
    rw [Basis.map_apply, Basis.map_apply]
    exact (map_map_eq (i := (ContinuousMap.id S).restrict A) (f := f) (f' := restrictPair f h)
      (j := (ContinuousMap.id T).restrict B) (mapsTo_empty _ _) (mapsTo_empty _ _)
      (mapsTo_empty _ _) (mapsTo_empty _ _) rfl _).trans (congrArg _ (b.map_zero i))
  connecting_part i := by
    rw [Basis.map_apply, Basis.map_apply]
    exact (relativeCohomology.map_connecting ℤ ℤ f h (restrictPair f h) (fun _ => rfl)
      (mapsTo_empty _ _) 0 _).symm.trans (congrArg _ (b.connecting_part i))
  map_relOne i := by
    rw [Basis.map_apply, Basis.map_apply]
    exact (map_map_eq (i := .id S) (f := f) (f' := f) (j := .id T) (mapsTo_empty _ _) h
      (mapsTo_empty _ _) (mapsTo_empty _ _) rfl (b.relOne _)).trans
        (congrArg _ (b.map_relOne i))

theorem map_map_symm {V W : Type w} [AddCommGroup V] [AddCommGroup W] (e : V ≃ₗ[ℤ] W) {m : ℕ}
    (b : Basis (Fin m) ℤ V) : (b.map e).map e.symm = b :=
  Basis.eq_of_apply_eq fun i => by simp

/-- Pullbacks of corresponding elements correspond. -/
theorem surfaceLine.IsRelative.pull {s : surfaceLine K d B} {t : pairLine K d B}
    (H : surfaceLine.IsRelative s t) {f : C(S, T)} {h : MapsTo f A B} (hf : IsLineIso f h)
    (hf' : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h)) :
    surfaceLine.IsRelative (surfaceLine.pull f h hf s) (pairLine.pull f h hf' t) := by
  obtain ⟨p, q, r, u, b, H⟩ := surfaceLine.isRelative_iff.1 H
  refine surfaceLine.isRelative_iff.2 ⟨p, q, r, u, b.map hf hf', ?_⟩
  refine Eq.trans (congrArg₂ (s.1 _ _) ?_ (map_map_symm _ b.one)) (H.trans
    (congrArg₂ (t.1 _ _) (map_map_symm _ b.relZero) (map_map_symm _ b.relOne)).symm)
  refine Basis.eq_of_apply_eq fun i => ?_
  rw [Basis.map_apply, LinearEquiv.symm_apply_eq]
  induction i using Fin.addCases <;> simp [AdaptedBases.map]

end Pull

section Collars

variable {K : Type v} [CommRing K] {d : ℤ} {k n : ℕ} {T : Type} [TopologicalSpace T]
  {a : Fin k → C(ExtendedSimplex n × halfAnnulus, T)} {A : Set T}

/-- Each element of the line of a space with collars corresponds to one of the line of the pair. -/
theorem exists_relativeEquiv (ha : ∀ i, IsOpenEmbedding (a i))
    (hne : ∀ i j, i ≠ j → ∀ p q, a i p ≠ a j q) (hA : ∀ q, q ∈ A ↔ ∃ i p, a i p = q)
    (r : Res (relCoboundary A)) : ∃ e : surfaceLine K d A ≃ₗ[K] pairLine K d A,
      ∀ s t, surfaceLine.IsRelative s t ↔ e s = t := by
  have h := isPairGluing_collarMap ha hne hA
  have hW : A = ∅ ∪ range (collarMap a) := Set.ext h.mem_left
  subst hW
  have hY := (nonempty_res_of_bijective h.bijective_right₀ h.bijective_right₁
    (CollarSpace.nonempty_res k n).some).some
  have := (bijective_map_of_isQuis (isQuis_of_bijective h.bijective_right₀ h.bijective_right₁) 1
    one_lt_two).1.subsingleton
  exact exists_relativeEquiv_of_isShortExact K d h.isShortExact_triple
    (Orientation.nonempty_of_res r).some (Orientation.nonempty_of_res hY).some (.empty _)

/-- The cohomology of disjoint collars in degree `0` has one generator for each of them. -/
theorem finrank_collars (ha : ∀ i, IsOpenEmbedding (a i))
    (hne : ∀ i j, i ≠ j → ∀ p q, a i p ≠ a j q) (hA : ∀ q, q ∈ A ↔ ∃ i p, a i p = q) :
    finrank ℤ (relativeCohomology ℤ A ℤ ∅ 0) = k := by
  have h := isPairGluing_collarMap ha hne hA
  have hW : A = ∅ ∪ range (collarMap a) := Set.ext h.mem_left
  subst hW
  have hb := bijective_map_of_isQuis (isQuis_of_bijective h.bijective_right₀ h.bijective_right₁) 0
    two_pos
  exact ((LinearEquiv.ofBijective _ hb).trans (CollarSpace.h0Equiv k n)).finrank_eq.trans (by simp)

end Collars

namespace OpenClosedFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} (X : OpenClosedFamily α β n)

/-- Each element of the line of a family of surfaces corresponds to one of the line of its
cohomology relative to the outgoing open collars. -/
theorem exists_relativeEquiv (K : Type v) [CommRing K] (d : ℤ) :
    ∃ e : surfaceLine K d X.outgoingPart ≃ₗ[K] pairLine K d X.outgoingPart,
      ∀ s t, surfaceLine.IsRelative s t ↔ e s = t :=
  X.nonempty_res.elim fun r => OpenModuli.exists_relativeEquiv X.isOpenEmbedding_outgoingMap
    X.outgoingMap_ne X.mem_outgoingPart r

theorem eulerChar_eq :
    (finrank ℤ (relativeCohomology ℤ _ ℤ X.outgoingPart 0) -
      finrank ℤ (relativeCohomology ℤ _ ℤ X.outgoingPart 1) : ℤ) =
    finrank ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0) -
      finrank ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 1) - β.numOpen := by
  obtain ⟨e, he⟩ := X.exists_relativeEquiv ℤ 0
  obtain ⟨p, q, r, u, x, x', y, z, z', -⟩ := (he 0 _).2 rfl
  have hk := finrank_collars X.isOpenEmbedding_outgoingMap X.outgoingMap_ne X.mem_outgoingPart
  rw [finrank_eq_card_basis y, Fintype.card_fin] at hk
  rw [finrank_eq_card_basis x, finrank_eq_card_basis x', finrank_eq_card_basis z,
    finrank_eq_card_basis z', ← hk]
  simp only [Fintype.card_fin]
  push_cast
  ring

end OpenClosedFamily

end StatementNotions.OpenModuli
