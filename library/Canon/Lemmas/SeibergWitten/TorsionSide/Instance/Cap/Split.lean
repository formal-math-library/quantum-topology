/-
Splittings of manifolds with torus ends along tori, and their composition.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Gluing
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Cut
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SeamField

/-!
# Splittings along tori

A splitting presents a manifold with torus ends as pieces: their ends are either ends of the
manifold or are joined in pairs with the coordinate along them reversed.  A splitting of a
manifold without ends is a cut.  A gluing is a splitting into its two factors, and a splitting of
the head piece of a splitting refines it.

## Main definitions

* `SeibergWitten.TorsionSide.TorusSplit`: the splittings.
* `SeibergWitten.TorsionSide.TorusSplit.toCut`: the cut of a manifold without ends.
* `SeibergWitten.TorsionSide.TorusSplit.refine`: a splitting of the head piece refines.
* `SeibergWitten.TorsionSide.TorusGluing.split`: the splitting of a gluing.

## Main results

* `SeibergWitten.TorsionSide.TorusSplit.toCut_sideMap_flip`,
  `SeibergWitten.TorsionSide.TorusSplit.isMatched_toCut`: coordinates of the two ends of a seam
  which correspond under its identification of tori differ by the flip in the cut, so such data
  are matched.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

namespace TorusManifold

variable {A B D : TorusManifold}

/-- The map on homology of a composite. -/
theorem mapH_comp_eq (g : C(B.carrier, D.carrier)) (f : C(A.carrier, B.carrier)) :
    mapH (g.comp f) = (mapH g).comp (mapH f) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨c, rfl⟩ := A.surjective_classMap x
  rw [AddMonoidHom.comp_apply, mapH_classMap, mapH_classMap, mapH_classMap,
    integralH1.map_comp_apply]

/-- The map on homology of the identity. -/
theorem mapH_id_eq : mapH (ContinuousMap.id A.carrier) = AddMonoidHom.id A.H := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨c, rfl⟩ := A.surjective_classMap x
  rw [mapH_classMap, integralH1.map_id]
  rfl

/-- Every point is below the ends or on the closed outer half of one. -/
theorem mem_inner_or (P : TorusManifold) (z : P.carrier) :
    z ∈ P.inner ∨ ∃ i p, 0 ≤ p.2 ∧ P.torusEnd i p = z := by
  by_cases h : z ∈ P.inner
  · exact Or.inl h
  · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 (notMem_compl_iff.1 h)
    exact Or.inr ⟨i, p, hp, e⟩

/-- An end and a point on it. -/
theorem torusEnd_inj (P : TorusManifold) {i j : Fin P.numEnds} {p q : Torus × ℝ}
    (h : P.torusEnd i p = P.torusEnd j q) : i = j ∧ p = q := by
  obtain rfl : i = j := by
    by_contra hne
    exact disjoint_left.1 (P.disjoint_torusEnd hne) ⟨p, rfl⟩ ⟨q, h.symm⟩
  exact ⟨rfl, (P.isOpenEmbedding_torusEnd i).injective h⟩

/-- Without ends every point is inner. -/
theorem mem_inner_of_numEnds_eq_zero (P : TorusManifold) (h : P.numEnds = 0) (z : P.carrier) :
    z ∈ P.inner :=
  (P.mem_inner_or z).resolve_right fun ⟨i, _⟩ => absurd i.isLt (by omega)

/-- The family of pieces with a head piece and further ones. -/
abbrev headed {κ : Type} (A : TorusManifold) (T : κ → TorusManifold) (i : Option κ) :
    TorusManifold :=
  i.elim A T

end TorusManifold

/-- `E` split into the pieces `Q` along tori. -/
structure TorusSplit (E : TorusManifold) {κ : Type} (Q : κ → TorusManifold) where
  /-- The embeddings of the pieces. -/
  incl : ∀ b, C((Q b).carrier, E.carrier)
  /-- They are open. -/
  isOpenEmbedding_incl : ∀ b, Topology.IsOpenEmbedding (incl b)
  /-- They are smooth, as are their inverses. -/
  isLocalDiffeomorph_incl : ∀ b, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (incl b)
  /-- They preserve orientation. -/
  preserves_incl : ∀ b, (Q b).orientation.Preserves E.orientation (incl b)
  /-- The number of seams. -/
  numSeams : ℕ
  /-- The ends of the pieces: sides of seams, `false` the first, and ends of `E`. -/
  side : (Fin numSeams × Bool) ⊕ Fin E.numEnds ≃ Σ b, Fin (Q b).numEnds
  /-- The identifications of the tori. -/
  seamMap : Fin numSeams →
    Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus
  /-- The outer ends go to those of `E`. -/
  incl_outer : ∀ i p,
    incl (side (Sum.inr i)).1 ((Q _).torusEnd (side (Sum.inr i)).2 p) = E.torusEnd i p
  /-- The two sides of a seam are identified with the coordinate reversed. -/
  incl_seam : ∀ k q t,
    incl (side (Sum.inl (k, false))).1 ((Q _).torusEnd (side (Sum.inl (k, false))).2 (q, t)) =
      incl (side (Sum.inl (k, true))).1
        ((Q _).torusEnd (side (Sum.inl (k, true))).2 (seamMap k q, -t))
  /-- The inner parts are below the ends of `E`. -/
  incl_mem_inner : ∀ b, ∀ z ∈ (Q b).inner, incl b z ∈ E.inner
  /-- The middle tori are below the ends of `E`. -/
  middle_mem_inner : ∀ k p, p.2 = 0 →
    incl (side (Sum.inl (k, false))).1 ((Q _).torusEnd (side (Sum.inl (k, false))).2 p) ∈ E.inner
  /-- The inner parts and the middle tori cover what is below the ends. -/
  cover : ∀ x ∈ E.inner, (∃ b, ∃ z ∈ (Q b).inner, incl b z = x) ∨ ∃ k p, p.2 = 0 ∧
    incl (side (Sum.inl (k, false))).1 ((Q _).torusEnd (side (Sum.inl (k, false))).2 p) = x
  /-- The inner parts of different pieces are apart. -/
  eq_of_incl_eq : ∀ b c, ∀ z ∈ (Q b).inner, ∀ z' ∈ (Q c).inner, incl b z = incl c z' → b = c
  /-- They are apart from the middle tori. -/
  incl_ne_middle : ∀ b, ∀ z ∈ (Q b).inner, ∀ k p, p.2 = 0 → incl b z ≠
    incl (side (Sum.inl (k, false))).1 ((Q _).torusEnd (side (Sum.inl (k, false))).2 p)
  /-- The middle tori are apart. -/
  eq_of_middle_eq : ∀ k l p q, p.2 = 0 → q.2 = 0 →
    incl (side (Sum.inl (k, false))).1 ((Q _).torusEnd (side (Sum.inl (k, false))).2 p) =
      incl (side (Sum.inl (l, false))).1 ((Q _).torusEnd (side (Sum.inl (l, false))).2 q) →
        k = l

namespace TorusSplit

variable {E : TorusManifold} {κ : Type} {Q : κ → TorusManifold} (S : TorusSplit E Q)

/-- A splitting is linear when its tori are identified by automorphisms of the torus. -/
def IsLinear : Prop :=
  ∀ k a b, S.seamMap k (a * b) = S.seamMap k a * S.seamMap k b

/-- The map on homology of a piece. -/
abbrev inclH (b : κ) : (Q b).H →+ E.H :=
  TorusManifold.mapH (S.incl b)

/-- A point on an end of a piece, in `E`. -/
def point (s : Σ b, Fin (Q b).numEnds) (p : Torus × ℝ) : E.carrier :=
  S.incl s.1 ((Q s.1).torusEnd s.2 p)

/-- The trivial splitting. -/
def refl (E : TorusManifold) : TorusSplit E (TorusManifold.headed E Empty.elim) where
  incl
    | none => ContinuousMap.id _
    | some b => b.elim
  isOpenEmbedding_incl
    | none => .id
    | some b => b.elim
  isLocalDiffeomorph_incl
    | none => (Diffeomorph.refl (𝓡 3) E.carrier ∞).isLocalDiffeomorph
    | some b => b.elim
  preserves_incl
    | none => Manifold.Orientation.Preserves.id E.orientation
    | some b => b.elim
  numSeams := 0
  side :=
    { toFun := Sum.elim (fun k => k.1.elim0) fun i => ⟨none, i⟩
      invFun := fun s => match s with
        | ⟨none, i⟩ => Sum.inr i
        | ⟨some b, _⟩ => b.elim
      left_inv := fun s => match s with
        | .inl k => k.1.elim0
        | .inr _ => rfl
      right_inv := fun s => match s with
        | ⟨none, _⟩ => rfl
        | ⟨some b, _⟩ => b.elim }
  seamMap k := k.elim0
  incl_outer _ _ := rfl
  incl_seam k := k.elim0
  incl_mem_inner
    | none => fun _ hz => hz
    | some b => b.elim
  middle_mem_inner k := k.elim0
  cover x hx := Or.inl ⟨none, x, hx, rfl⟩
  eq_of_incl_eq
    | none, none => fun _ _ _ _ _ => rfl
    | some b, _ => b.elim
    | _, some b => b.elim
  incl_ne_middle _ _ _ k := k.elim0
  eq_of_middle_eq k := k.elim0

theorem inclH_refl (E : TorusManifold) : (refl E).inclH none = AddMonoidHom.id E.H :=
  TorusManifold.mapH_id_eq

/-- **The cut of a splitting of a manifold without ends.** -/
def toCut (h : E.numEnds = 0) : TorusCut E Q :=
  haveI : IsEmpty (Fin E.numEnds) := by rw [h]; infer_instance
  { incl := S.incl
    isOpenEmbedding_incl := S.isOpenEmbedding_incl
    isLocalDiffeomorph_incl := S.isLocalDiffeomorph_incl
    preserves_incl := S.preserves_incl
    numSeams := S.numSeams
    side := (Equiv.sumEmpty _ _).symm.trans S.side
    cover := fun x => S.cover x (E.mem_inner_of_numEnds_eq_zero h x)
    eq_of_incl_eq := S.eq_of_incl_eq
    incl_ne_middle := S.incl_ne_middle
    eq_of_middle_eq := S.eq_of_middle_eq }

/-- **Seams of the cut.**  Coordinates of the two ends of a seam, keeping the coordinate along
them, which correspond under its identification of tori differ by the flip. -/
theorem toCut_sideMap_flip (h : E.numEnds = 0) {n : κ → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (Q a).H}
    (d : ∀ a, (Q a).Data (b a)) (k : Fin (S.toCut h).numSeams) (y : Fin 3 → ℝ)
    (hy : S.seamMap k
        (torusCover ((d _).endCoord ((S.toCut h).side (k, false)).2 y)).1 =
      (torusCover
        ((d _).endCoord ((S.toCut h).side (k, true)).2 (seamFlip y))).1) :
    (S.toCut h).sideMap d (k, false) y = (S.toCut h).sideMap d (k, true) (seamFlip y) := by
  refine (S.incl_seam k (torusCover
    ((d _).endCoord ((S.toCut h).side (k, false)).2 y)).1 _).trans ?_
  rw [hy]
  refine congrArg (fun t => S.incl _ ((Q _).torusEnd _ (_, t))) ?_
  show -((d _).endCoord ((S.toCut h).side (k, false)).2 y 2) =
    (d _).endCoord ((S.toCut h).side (k, true)).2 (seamFlip y) 2
  rw [(d _).endCoord_two, (d _).endCoord_two]
  rfl

/-- **Matched data of a splitting**: one strength, and coordinates of the two ends of every seam
which correspond under its identification of tori. -/
theorem isMatched_toCut (h : E.numEnds = 0) {n : κ → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (Q a).H}
    {d : ∀ a, (Q a).Data (b a)} {r : ℝ} (hr : ∀ a, (d a).strength = r)
    (hd : ∀ (k : Fin (S.toCut h).numSeams) (y : Fin 3 → ℝ), S.seamMap k
        (torusCover ((d _).endCoord ((S.toCut h).side (k, false)).2 y)).1 =
      (torusCover ((d _).endCoord ((S.toCut h).side (k, true)).2 (seamFlip y))).1) :
    (S.toCut h).IsMatched d r :=
  ⟨hr, fun k y => S.toCut_sideMap_flip h d k y (hd k y)⟩

section Refine

variable {M A : TorusManifold} {κ' : Type} {T : κ → TorusManifold} {T' : κ' → TorusManifold}
  (S : TorusSplit E (TorusManifold.headed M T)) (R : TorusSplit M (TorusManifold.headed A T'))

/-- The ends of the refined pieces. -/
private def endsEquiv :
    (Σ b, Fin (TorusManifold.headed A T' b).numEnds) ⊕ (Σ j, Fin (T j).numEnds) ≃
      Σ b, Fin (TorusManifold.headed A (Sum.elim T' T) b).numEnds where
  toFun
    | .inl ⟨none, i⟩ => ⟨none, i⟩
    | .inl ⟨some j, i⟩ => ⟨some (.inl j), i⟩
    | .inr ⟨j, i⟩ => ⟨some (.inr j), i⟩
  invFun
    | ⟨none, i⟩ => .inl ⟨none, i⟩
    | ⟨some (.inl j), i⟩ => .inl ⟨some j, i⟩
    | ⟨some (.inr j), i⟩ => .inr ⟨j, i⟩
  left_inv
    | .inl ⟨none, _⟩ => rfl
    | .inl ⟨some _, _⟩ => rfl
    | .inr _ => rfl
  right_inv
    | ⟨none, _⟩ => rfl
    | ⟨some (.inl _), _⟩ => rfl
    | ⟨some (.inr _), _⟩ => rfl

/-- The ends of a family with a head piece. -/
private def headEquiv :
    (Σ b, Fin (TorusManifold.headed M T b).numEnds) ≃ Fin M.numEnds ⊕ Σ j, Fin (T j).numEnds where
  toFun
    | ⟨none, i⟩ => .inl i
    | ⟨some j, i⟩ => .inr ⟨j, i⟩
  invFun
    | .inl i => ⟨none, i⟩
    | .inr ⟨j, i⟩ => ⟨some j, i⟩
  left_inv
    | ⟨none, _⟩ => rfl
    | ⟨some _, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

/-- The sides and outer ends of the refinement: the seams of the head piece come first. -/
private def refineSide :
    (Fin (R.numSeams + S.numSeams) × Bool) ⊕ Fin E.numEnds ≃
      Σ b, Fin (TorusManifold.headed A (Sum.elim T' T) b).numEnds :=
  ((finSumFinEquiv.symm.prodCongr (Equiv.refl Bool)).trans
      (Equiv.sumProdDistrib _ _ _)).sumCongr (Equiv.refl _) |>.trans
    ((Equiv.sumAssoc _ _ _).trans
      (((Equiv.refl _).sumCongr (S.side.trans headEquiv)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans
          ((R.side.sumCongr (Equiv.refl _)).trans endsEquiv))))

/-- A piece of the refinement in `E`. -/
private def refineIncl : ∀ b,
    C((TorusManifold.headed A (Sum.elim T' T) b).carrier, E.carrier)
  | none => (S.incl none).comp (R.incl none)
  | some (.inl j) => (S.incl none).comp (R.incl (some j))
  | some (.inr j) => S.incl (some j)

private def refinePoint (s : Σ b, Fin (TorusManifold.headed A (Sum.elim T' T) b).numEnds)
    (p : Torus × ℝ) : E.carrier :=
  refineIncl S R s.1 ((TorusManifold.headed A (Sum.elim T' T) s.1).torusEnd s.2 p)

private theorem refinePoint_inl :
    ∀ (s : Σ b, Fin (TorusManifold.headed A T' b).numEnds) (p : Torus × ℝ),
      refinePoint S R (endsEquiv (T := T) (.inl s)) p = S.incl none (R.point s p)
  | ⟨none, _⟩, _ => rfl
  | ⟨some _, _⟩, _ => rfl

private theorem refinePoint_headEquiv :
    ∀ (s : Σ b, Fin (TorusManifold.headed M T b).numEnds) (p : Torus × ℝ),
      refinePoint S R
        (endsEquiv (((Equiv.refl _).sumCongr (headEquiv.trans (Equiv.refl _)) |>.trans
          ((Equiv.sumAssoc _ _ _).symm.trans (R.side.sumCongr (Equiv.refl _)))) (.inr s))) p =
        S.point s p
  | ⟨none, i⟩, p => (refinePoint_inl S R _ p).trans (congrArg (S.incl none) (R.incl_outer i p))
  | ⟨some _, _⟩, _ => rfl

private theorem refinePoint_new (k : Fin R.numSeams) (c : Bool) (p : Torus × ℝ) :
    refinePoint S R (refineSide S R (.inl (finSumFinEquiv (.inl k), c))) p =
      S.incl none (R.point (R.side (.inl (k, c))) p) := by
  simp only [refineSide, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply,
    Equiv.sumProdDistrib_apply_left, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_symm_apply_inl,
    Equiv.refl_apply]
  exact refinePoint_inl S R _ p

private theorem refinePoint_old (k : Fin S.numSeams) (c : Bool) (p : Torus × ℝ) :
    refinePoint S R (refineSide S R (.inl (finSumFinEquiv (.inr k), c))) p =
      S.point (S.side (.inl (k, c))) p := by
  rw [← refinePoint_headEquiv S R (S.side (.inl (k, c))) p]
  simp only [refineSide, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply,
    Equiv.sumProdDistrib_apply_right, Equiv.sumAssoc_apply_inl_inr, Equiv.refl_apply]

private theorem refinePoint_outer (i : Fin E.numEnds) (p : Torus × ℝ) :
    refinePoint S R (refineSide S R (.inr i)) p = E.torusEnd i p := by
  rw [← S.incl_outer i p]
  refine Eq.trans ?_ (refinePoint_headEquiv S R (S.side (.inr i)) p)
  simp only [refineSide, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.sumAssoc_apply_inr, Equiv.refl_apply]

/-- **Refining**: a splitting of the head piece gives a splitting into its pieces and the others. -/
def refine : TorusSplit E (TorusManifold.headed A (Sum.elim T' T)) where
  incl := refineIncl S R
  isOpenEmbedding_incl
    | none => (S.isOpenEmbedding_incl none).comp (R.isOpenEmbedding_incl none)
    | some (.inl j) => (S.isOpenEmbedding_incl none).comp (R.isOpenEmbedding_incl (some j))
    | some (.inr j) => S.isOpenEmbedding_incl (some j)
  isLocalDiffeomorph_incl
    | none => fun x => IsLocalDiffeomorphAt.comp (𝓡 3) E.carrier (R.isLocalDiffeomorph_incl none x)
        (S.isLocalDiffeomorph_incl none _)
    | some (.inl j) => fun x =>
        IsLocalDiffeomorphAt.comp (𝓡 3) E.carrier (R.isLocalDiffeomorph_incl (some j) x)
          (S.isLocalDiffeomorph_incl none _)
    | some (.inr j) => S.isLocalDiffeomorph_incl (some j)
  preserves_incl
    | none => (S.preserves_incl none).comp (R.preserves_incl none)
        ((S.isLocalDiffeomorph_incl none).mdifferentiable (by simp))
        ((R.isLocalDiffeomorph_incl none).mdifferentiable (by simp))
    | some (.inl j) => (S.preserves_incl none).comp (R.preserves_incl (some j))
        ((S.isLocalDiffeomorph_incl none).mdifferentiable (by simp))
        ((R.isLocalDiffeomorph_incl (some j)).mdifferentiable (by simp))
    | some (.inr j) => S.preserves_incl (some j)
  numSeams := R.numSeams + S.numSeams
  side := refineSide S R
  seamMap k := Sum.elim R.seamMap S.seamMap (finSumFinEquiv.symm k)
  incl_outer := refinePoint_outer S R
  incl_seam k q t := by
    obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k <;> simp only [Equiv.symm_apply_apply]
    · show refinePoint S R _ _ = refinePoint S R _ _
      rw [refinePoint_new, refinePoint_new]
      exact congrArg _ (R.incl_seam k q t)
    · show refinePoint S R _ _ = refinePoint S R _ _
      rw [refinePoint_old, refinePoint_old]
      exact S.incl_seam k q t
  incl_mem_inner
    | none => fun z hz => S.incl_mem_inner none _ (R.incl_mem_inner none z hz)
    | some (.inl j) => fun z hz => S.incl_mem_inner none _ (R.incl_mem_inner (some j) z hz)
    | some (.inr j) => S.incl_mem_inner (some j)
  middle_mem_inner k p hp := by
    show refinePoint S R _ p ∈ _
    obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k
    · rw [refinePoint_new]
      exact S.incl_mem_inner none _ (R.middle_mem_inner k p hp)
    · rw [refinePoint_old]
      exact S.middle_mem_inner k p hp
  cover x hx := by
    rcases S.cover x hx with ⟨_ | j, z, hz, rfl⟩ | ⟨k, p, hp, e⟩
    · rcases R.cover z hz with ⟨_ | j, w, hw, rfl⟩ | ⟨k, p, hp, e⟩
      · exact Or.inl ⟨none, w, hw, rfl⟩
      · exact Or.inl ⟨some (.inl j), w, hw, rfl⟩
      · refine Or.inr ⟨finSumFinEquiv (.inl k), p, hp, ?_⟩
        exact (refinePoint_new S R k false p).trans (congrArg _ e)
    · exact Or.inl ⟨some (.inr j), z, hz, rfl⟩
    · exact Or.inr ⟨finSumFinEquiv (.inr k), p, hp, (refinePoint_old S R k false p).trans e⟩
  eq_of_incl_eq := by
    have key : ∀ b c, ∀ z ∈ (TorusManifold.headed A T' b).inner,
        ∀ z' ∈ (TorusManifold.headed A T' c).inner,
        S.incl none (R.incl b z) = S.incl none (R.incl c z') → b = c := fun b c z hz z' hz' e =>
      R.eq_of_incl_eq b c z hz z' hz' ((S.isOpenEmbedding_incl none).injective e)
    have far : ∀ b j, ∀ z ∈ (TorusManifold.headed A T' b).inner, ∀ z' ∈ (T j).inner,
        S.incl none (R.incl b z) ≠ S.incl (some j) z' := fun b j z hz z' hz' e =>
      Option.some_ne_none j
        (S.eq_of_incl_eq none (some j) _ (R.incl_mem_inner b z hz) z' hz' e).symm
    rintro (_ | j | j) (_ | l | l) z hz z' hz' e
    · rfl
    · cases key none (some l) z hz z' hz' e
    · exact absurd e (far none l z hz z' hz')
    · cases key (some j) none z hz z' hz' e
    · cases key (some j) (some l) z hz z' hz' e
      rfl
    · exact absurd e (far (some j) l z hz z' hz')
    · exact absurd e.symm (far none j z' hz' z hz)
    · exact absurd e.symm (far (some l) j z' hz' z hz)
    · cases S.eq_of_incl_eq (some j) (some l) z hz z' hz' e
      rfl
  incl_ne_middle b z hz k p hp := by
    show refineIncl S R b z ≠ refinePoint S R _ p
    obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k
    · rw [refinePoint_new]
      have hm : R.point (R.side (.inl (k, false))) p ∈ M.inner := R.middle_mem_inner k p hp
      rcases b with _ | j | j
      · exact fun e => R.incl_ne_middle none z hz k p hp
          ((S.isOpenEmbedding_incl none).injective e)
      · exact fun e => R.incl_ne_middle (some j) z hz k p hp
          ((S.isOpenEmbedding_incl none).injective e)
      · exact fun e => Option.some_ne_none j (S.eq_of_incl_eq (some j) none z hz _ hm e)
    · rw [refinePoint_old]
      rcases b with _ | j | j
      · exact S.incl_ne_middle none _ (R.incl_mem_inner none z hz) k p hp
      · exact S.incl_ne_middle none _ (R.incl_mem_inner (some j) z hz) k p hp
      · exact S.incl_ne_middle (some j) z hz k p hp
  eq_of_middle_eq k l p q hp hq := by
    show refinePoint S R _ p = refinePoint S R _ q → k = l
    obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k <;>
      obtain ⟨l | l, rfl⟩ := finSumFinEquiv.surjective l <;>
      simp only [refinePoint_new, refinePoint_old] <;> intro e
    · rw [R.eq_of_middle_eq k l p q hp hq ((S.isOpenEmbedding_incl none).injective e)]
    · exact absurd e (S.incl_ne_middle none _ (R.middle_mem_inner k p hp) l q hq)
    · exact absurd e.symm (S.incl_ne_middle none _ (R.middle_mem_inner l q hq) k p hp)
    · rw [S.eq_of_middle_eq k l p q hp hq e]

/-- The seams of the refined piece in the refinement. -/
theorem point_side_refine_inl (k : Fin R.numSeams) (c : Bool) (p : Torus × ℝ) :
    (S.refine R).point ((S.refine R).side (.inl (finSumFinEquiv (.inl k), c))) p =
      S.incl none (R.point (R.side (.inl (k, c))) p) :=
  refinePoint_new S R k c p

/-- The seams of the split manifold in the refinement. -/
theorem point_side_refine_inr (k : Fin S.numSeams) (c : Bool) (p : Torus × ℝ) :
    (S.refine R).point ((S.refine R).side (.inl (finSumFinEquiv (.inr k), c))) p =
      S.point (S.side (.inl (k, c))) p :=
  refinePoint_old S R k c p

theorem inclH_refine_none : (S.refine R).inclH none = (S.inclH none).comp (R.inclH none) :=
  TorusManifold.mapH_comp_eq _ _

theorem inclH_refine_inl (j : κ') :
    (S.refine R).inclH (some (.inl j)) = (S.inclH none).comp (R.inclH (some j)) :=
  TorusManifold.mapH_comp_eq _ _

/-- The pieces at a new seam of a refinement are those of the splitting of the head piece. -/
theorem refine_side_fst_new (k : Fin R.numSeams) (c : Bool) :
    ((S.refine R).side (.inl (finSumFinEquiv (.inl k), c))).1 =
      (R.side (.inl (k, c))).1.map Sum.inl := by
  show (refineSide S R (.inl (finSumFinEquiv (.inl k), c))).1 = _
  simp only [refineSide, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply,
    Equiv.sumProdDistrib_apply_left, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_symm_apply_inl,
    Equiv.refl_apply]
  rcases R.side (.inl (k, c)) with ⟨_ | j, i⟩ <;> rfl

/-- A side of an old seam on another piece stays. -/
theorem refine_side_fst_old_some {k : Fin S.numSeams} {c : Bool} {j : κ}
    (h : (S.side (.inl (k, c))).1 = some j) :
    ((S.refine R).side (.inl (finSumFinEquiv (.inr k), c))).1 = some (.inr j) := by
  show (refineSide S R (.inl (finSumFinEquiv (.inr k), c))).1 = _
  simp only [refineSide, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply,
    Equiv.sumProdDistrib_apply_right, Equiv.sumAssoc_apply_inl_inr, Equiv.refl_apply]
  generalize S.side (.inl (k, c)) = σ at h ⊢
  obtain ⟨_ | j', i⟩ := σ
  · cases h
  · cases h
    rfl

/-- A side of an old seam on the head piece is an outer end of its splitting. -/
theorem exists_refine_side_fst_old_none {k : Fin S.numSeams} {c : Bool}
    (h : (S.side (.inl (k, c))).1 = none) :
    ∃ i, ((S.refine R).side (.inl (finSumFinEquiv (.inr k), c))).1 =
      (R.side (.inr i)).1.map Sum.inl := by
  show ∃ i, (refineSide S R (.inl (finSumFinEquiv (.inr k), c))).1 = _
  simp only [refineSide, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply,
    Equiv.sumProdDistrib_apply_right, Equiv.sumAssoc_apply_inl_inr, Equiv.refl_apply]
  generalize S.side (.inl (k, c)) = σ at h ⊢
  obtain ⟨_ | j', i⟩ := σ
  · refine ⟨i, ?_⟩
    show (endsEquiv (.inl (R.side (.inr i)))).1 = _
    rcases R.side (.inr i) with ⟨_ | j, i'⟩ <;> rfl
  · cases h

theorem IsLinear.refine {S : TorusSplit E (TorusManifold.headed M T)}
    {R : TorusSplit M (TorusManifold.headed A T')} (hS : S.IsLinear) (hR : R.IsLinear) :
    (S.refine R).IsLinear := fun k => by
  intro a b
  show Sum.elim R.seamMap S.seamMap (finSumFinEquiv.symm k) (a * b) = _
  obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k
  · simpa [TorusSplit.refine] using hR k a b
  · simpa [TorusSplit.refine] using hS k a b

end Refine

end TorusSplit

namespace TorusGluing

variable {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)

/-- The ends of the two factors are sides of seams or ends of the glued manifold. -/
private def endOf : (Fin f.numSeams × Bool) ⊕ Fin M.numEnds →
    Σ b, Fin (TorusManifold.headed E₁ (fun _ : Unit => E₂) b).numEnds
  | .inl (k, false) => ⟨none, f.slot₁ k⟩
  | .inl (k, true) => ⟨some (), f.slot₂ k⟩
  | .inr j => (f.endEquiv.symm j).elim (fun i => ⟨none, i.1⟩) fun i => ⟨some (), i.1⟩

private theorem bijective_endOf : Function.Bijective f.endOf := by
  have hout : ∀ i, f.endOf (.inr (f.endEquiv i)) =
      i.elim (fun i => ⟨none, i.1⟩) fun i => ⟨some (), i.1⟩ := fun i =>
    congrArg (Sum.elim _ _) (f.endEquiv.symm_apply_apply i)
  refine ⟨?_, ?_⟩
  · have hne : ∀ {i : Fin E₁.numEnds} {j : Fin E₂.numEnds},
        ¬ (⟨none, i⟩ : Σ b, Fin (TorusManifold.headed E₁ (fun _ : Unit => E₂) b).numEnds) =
          ⟨some (), j⟩ := fun h => Option.some_ne_none () (congrArg Sigma.fst h).symm
    have hsnd : ∀ {b} {i j : Fin (TorusManifold.headed E₁ (fun _ : Unit => E₂) b).numEnds},
        (⟨b, i⟩ : Σ b, Fin (TorusManifold.headed E₁ (fun _ : Unit => E₂) b).numEnds) = ⟨b, j⟩ →
          i = j := fun h => eq_of_heq (Sigma.ext_iff.1 h).2
    rintro (⟨k, c⟩ | j) (⟨l, c'⟩ | j') h
    · cases c <;> cases c'
      · rw [f.slot₁.injective (hsnd h)]
      · exact absurd h hne
      · exact absurd h.symm hne
      · rw [f.slot₂.injective (hsnd h)]
    · obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j' <;> rw [hout] at h <;> cases c
      · exact absurd ⟨k, hsnd h⟩ i.2
      · exact absurd h.symm hne
      · exact absurd h hne
      · exact absurd ⟨k, hsnd h⟩ i.2
    · obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j <;> rw [hout] at h <;> cases c'
      · exact absurd ⟨l, (hsnd h).symm⟩ i.2
      · exact absurd h hne
      · exact absurd h.symm hne
      · exact absurd ⟨l, (hsnd h).symm⟩ i.2
    · obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j <;>
        obtain ⟨i' | i', rfl⟩ := f.endEquiv.surjective j' <;> rw [hout, hout] at h
      · rw [Subtype.ext (hsnd h)]
      · exact absurd h hne
      · exact absurd h.symm hne
      · rw [Subtype.ext (hsnd h)]
  · rintro ⟨_ | ⟨⟩, i⟩
    · by_cases hi : i ∈ range f.slot₁
      · obtain ⟨k, rfl⟩ := hi
        exact ⟨.inl (k, false), rfl⟩
      · exact ⟨.inr (f.endEquiv (.inl ⟨i, hi⟩)), hout _⟩
    · by_cases hi : i ∈ range f.slot₂
      · obtain ⟨k, rfl⟩ := hi
        exact ⟨.inl (k, true), rfl⟩
      · exact ⟨.inr (f.endEquiv (.inr ⟨i, hi⟩)), hout _⟩

private theorem incl₁_mem_inner {z : E₁.carrier} (hz : z ∈ E₁.inner) : f.incl₁ z ∈ M.inner := by
  refine (M.mem_inner_or _).resolve_right fun ⟨j, p, hp, e⟩ => ?_
  obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j
  · rw [← f.incl₁_torusEnd i p] at e
    rw [← f.isOpenEmbedding_incl₁.injective e, E₁.torusEnd_mem_inner_iff] at hz
    exact not_le.2 hz hp
  · rw [← f.incl₂_torusEnd i p] at e
    obtain ⟨k, q, -, hw⟩ := f.exists_seam_of_incl_eq e.symm
    exact i.2 ⟨k, (E₂.torusEnd_inj hw).1⟩

private theorem incl₂_mem_inner {w : E₂.carrier} (hw : w ∈ E₂.inner) : f.incl₂ w ∈ M.inner := by
  refine (M.mem_inner_or _).resolve_right fun ⟨j, p, hp, e⟩ => ?_
  obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j
  · rw [← f.incl₁_torusEnd i p] at e
    obtain ⟨k, q, hz, -⟩ := f.exists_seam_of_incl_eq e
    exact i.2 ⟨k, (E₁.torusEnd_inj hz).1⟩
  · rw [← f.incl₂_torusEnd i p] at e
    rw [← f.isOpenEmbedding_incl₂.injective e, E₂.torusEnd_mem_inner_iff] at hw
    exact not_le.2 hw hp

private theorem middle_mem (k : Fin f.numSeams) (p : Torus × ℝ) :
    f.incl₁ (E₁.torusEnd (f.slot₁ k) p) ∈ M.inner := by
  refine (M.mem_inner_or _).resolve_right fun ⟨j, p', _, e⟩ => ?_
  obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j
  · rw [← f.incl₁_torusEnd i p'] at e
    exact i.2 ⟨k, ((E₁.torusEnd_inj (f.isOpenEmbedding_incl₁.injective e)).1).symm⟩
  · rw [← f.incl₂_torusEnd i p', show p = (p.1, p.2) from rfl, f.incl_seam] at e
    exact i.2 ⟨k, ((E₂.torusEnd_inj (f.isOpenEmbedding_incl₂.injective e)).1).symm⟩

/-- **The splitting of a gluing** into its factors. -/
def split : TorusSplit M (TorusManifold.headed E₁ fun _ : Unit => E₂) where
  incl
    | none => f.incl₁
    | some _ => f.incl₂
  isOpenEmbedding_incl
    | none => f.isOpenEmbedding_incl₁
    | some _ => f.isOpenEmbedding_incl₂
  isLocalDiffeomorph_incl
    | none => f.isLocalDiffeomorph_incl₁
    | some _ => f.isLocalDiffeomorph_incl₂
  preserves_incl
    | none => f.preserves_incl₁
    | some _ => f.preserves_incl₂
  numSeams := f.numSeams
  side := Equiv.ofBijective f.endOf f.bijective_endOf
  seamMap := f.seamMap
  incl_outer j p := by
    refine Eq.trans ?_ (congrArg (fun j => M.torusEnd j p) (f.endEquiv.apply_symm_apply j))
    rw [show Equiv.ofBijective f.endOf f.bijective_endOf (Sum.inr j) =
      (f.endEquiv.symm j).elim (fun i => ⟨none, i.1⟩) fun i => ⟨some (), i.1⟩ from rfl]
    generalize f.endEquiv.symm j = x
    rcases x with i | i
    · exact f.incl₁_torusEnd i p
    · exact f.incl₂_torusEnd i p
  incl_seam k q t := f.incl_seam k q t
  incl_mem_inner
    | none => fun _ => f.incl₁_mem_inner
    | some _ => fun _ => f.incl₂_mem_inner
  middle_mem_inner k p _ := f.middle_mem k p
  cover x hx := by
    rcases f.range_union.ge (mem_univ x) with ⟨z, rfl⟩ | ⟨w, rfl⟩
    · rcases E₁.mem_inner_or z with hz | ⟨i, p, hp, rfl⟩
      · exact Or.inl ⟨none, z, hz, rfl⟩
      · by_cases hi : i ∈ range f.slot₁
        · obtain ⟨k, rfl⟩ := hi
          rcases hp.eq_or_lt with hp | hp
          · exact Or.inr ⟨k, p, hp.symm, rfl⟩
          · refine Or.inl ⟨some (), E₂.torusEnd (f.slot₂ k) (f.seamMap k p.1, -p.2),
              (E₂.torusEnd_mem_inner_iff _ _).2 (neg_neg_of_pos hp), ?_⟩
            exact (f.incl_seam k p.1 p.2).symm
        · rw [f.incl₁_torusEnd ⟨i, hi⟩ p, M.torusEnd_mem_inner_iff] at hx
          exact absurd hp (not_le.2 hx)
    · rcases E₂.mem_inner_or w with hw | ⟨i, p, hp, rfl⟩
      · exact Or.inl ⟨some (), w, hw, rfl⟩
      · by_cases hi : i ∈ range f.slot₂
        · obtain ⟨k, rfl⟩ := hi
          have e : f.incl₁ (E₁.torusEnd (f.slot₁ k) ((f.seamMap k).symm p.1, -p.2)) =
              f.incl₂ (E₂.torusEnd (f.slot₂ k) p) := by
            rw [f.incl_seam, Diffeomorph.apply_symm_apply, neg_neg]
          rcases hp.eq_or_lt with hp | hp
          · exact Or.inr ⟨k, _, by simp [← hp], e⟩
          · exact Or.inl ⟨none, _, (E₁.torusEnd_mem_inner_iff _ _).2 (neg_neg_of_pos hp), e⟩
        · rw [f.incl₂_torusEnd ⟨i, hi⟩ p, M.torusEnd_mem_inner_iff] at hx
          exact absurd hp (not_le.2 hx)
  eq_of_incl_eq := by
    have key : ∀ z ∈ E₁.inner, ∀ w ∈ E₂.inner, f.incl₁ z ≠ f.incl₂ w := fun z hz w hw e => by
      obtain ⟨k, q, rfl, rfl⟩ := f.exists_seam_of_incl_eq e
      rw [TorusManifold.torusEnd_mem_inner_iff] at hz hw
      simp only [Left.neg_neg_iff] at hw
      linarith
    rintro (_ | ⟨⟩) (_ | ⟨⟩) z hz z' hz' e
    · rfl
    · exact absurd e (key z hz z' hz')
    · exact absurd e.symm (key z' hz' z hz)
    · rfl
  incl_ne_middle b z hz k p hp := by
    show _ ≠ f.incl₁ (E₁.torusEnd (f.slot₁ k) p)
    rcases b with _ | ⟨⟩ <;> intro e
    · rw [f.isOpenEmbedding_incl₁.injective e] at hz
      exact absurd ((E₁.torusEnd_mem_inner_iff _ _).1 hz) (by rw [hp]; exact lt_irrefl _)
    · rw [show p = (p.1, p.2) from rfl, f.incl_seam] at e
      rw [f.isOpenEmbedding_incl₂.injective e] at hz
      have hz' : -p.2 < 0 := (E₂.torusEnd_mem_inner_iff _ _).1 hz
      rw [hp, neg_zero] at hz'
      exact lt_irrefl _ hz' 
  eq_of_middle_eq k l p q _ _ e :=
    f.slot₁.injective (E₁.torusEnd_inj (f.isOpenEmbedding_incl₁.injective e)).1

theorem inclH_split_none : f.split.inclH none = f.inclH₁ :=
  rfl

theorem inclH_split_some : f.split.inclH (some ()) = f.inclH₂ :=
  rfl

/-- A seam of a gluing in a refinement by it joins the slots of the factors. -/
theorem refine_split_side {E : TorusManifold} {κ : Type} {T : κ → TorusManifold}
    (S : TorusSplit E (TorusManifold.headed M T)) (k : Fin f.numSeams) :
    (S.refine f.split).side (.inl (finSumFinEquiv (.inl k), false)) = ⟨none, f.slot₁ k⟩ ∧
      (S.refine f.split).side (.inl (finSumFinEquiv (.inl k), true)) =
        ⟨some (.inl ()), f.slot₂ k⟩ := by
  show TorusSplit.refineSide S f.split (.inl (finSumFinEquiv (.inl k), false)) = _ ∧
    TorusSplit.refineSide S f.split (.inl (finSumFinEquiv (.inl k), true)) = _
  constructor <;>
  · simp only [TorusSplit.refineSide, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply,
      Equiv.sumProdDistrib_apply_left, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_symm_apply_inl,
      Equiv.refl_apply]
    rfl

theorem IsLinear.split {f : TorusGluing E₁ E₂ M} (hf : f.IsLinear) : f.split.IsLinear :=
  hf

end TorusGluing

end SeibergWitten.TorsionSide

end
