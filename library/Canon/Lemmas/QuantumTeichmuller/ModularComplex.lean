import Canon.QuantumTeichmuller.ModularComplex
import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.QuantumTeichmuller.FlipEquiv
import Canon.Lemmas.QuantumTeichmuller.ModularFlip

/-!
# The modular complex is connected and simply connected

This file studies the modular complex of a surface, whose vertices are the ideal triangulations
with the indexing of their edges forgotten, and the groupoid of equivariant arrows on them.

## Main results

* `FareySet.IdealTriangulation.modularVertex_eq_iff`: two triangulations give the same vertex
  exactly when they differ by the indexing of their edges.
* `FareySet.ModularVertex.pathHom`: the arrow of an edge path, with the trivial mapping class.
* `FareySet.ModularVertex.IsWalk.homotopic`: on a surface with finitely many edges, two edge
  paths with the same ends are homotopic: the modular complex is simply connected.
* `FareySet.ModularVertex.exists_isWalk`: on a surface with finitely many edges, any two vertices
  are joined by an edge path.
* `FareySet.ModularVertex.Arrow.mk_eq_mk_iff_of_finite`: on a surface with finitely many edges,
  an equivariant arrow is determined by its mapping class.
-/

open CategoryTheory

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

namespace IdealTriangulation

/-- A pair of cusps belongs to the vertex of a triangulation exactly when it is a lift of an
edge. -/
theorem mem_modularVertex_iff (T : IdealTriangulation G p cusp ι) (s : Sym2 C) :
    s ∈ T.modularVertex.1 ↔ T.IsEdge s :=
  Iff.rfl

/-- Re-indexing the edges of a triangulation does not change its vertex of the modular
complex. -/
theorem modularVertex_reindex (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) :
    (T.reindex α).modularVertex = T.modularVertex :=
  Subtype.ext (Set.ext fun s => isEdge_reindex_iff T α s)

/-- Two triangulations give the same vertex of the modular complex exactly when they differ by
the indexing of their edges. -/
theorem modularVertex_eq_iff {T T' : IdealTriangulation G p cusp ι} :
    T.modularVertex = T'.modularVertex ↔ ∃ α : Equiv.Perm ι, T' = T.reindex α := by
  constructor
  · intro h
    refine exists_reindex_of_isEdge_iff fun s => ?_
    rw [← mem_modularVertex_iff, ← mem_modularVertex_iff, h]
  · rintro ⟨α, rfl⟩
    exact (modularVertex_reindex T α).symm

end IdealTriangulation

namespace ModularVertex

open IdealTriangulation

/-- The two ends of an edge of the modular complex are distinct vertices. -/
theorem Adj.ne {v w : ModularVertex G p cusp ι} (h : v.Adj w) : v ≠ w := by
  obtain ⟨T, T', i, hf, rfl, rfl⟩ := h
  intro h
  obtain ⟨α, rfl⟩ := modularVertex_eq_iff.1 h
  exact hf.ne_reindex α⁻¹ (by rw [reindex_reindex, mul_inv_cancel, reindex_one])

/-- Two triangulations give vertices joined by an edge exactly when a diagonal exchange carries
the first to the second with its edges indexed anew. -/
theorem adj_modularVertex_iff {T T' : IdealTriangulation G p cusp ι} :
    T.modularVertex.Adj T'.modularVertex ↔
      ∃ (π : Equiv.Perm ι) (i : ι), T.IsFlip (T'.reindex π) i := by
  constructor
  · rintro ⟨U, U', i, hf, hU, hU'⟩
    obtain ⟨α, rfl⟩ := modularVertex_eq_iff.1 hU.symm
    obtain ⟨β, rfl⟩ := modularVertex_eq_iff.1 hU'.symm
    have h := hf.reindex α⁻¹
    rw [reindex_reindex, mul_inv_cancel, reindex_one, reindex_reindex] at h
    exact ⟨_, _, h⟩
  · rintro ⟨π, i, hf⟩
    exact ⟨T, T'.reindex π, i, hf, rfl, modularVertex_reindex T' π⟩

/-- Equal data give equal equivariant arrows. -/
theorem Arrow.mk_congr {v w : ModularVertex G p cusp ι} {φ φ' : orderNormalizer G C}
    {ℓ ℓ' : List (ModularVertex G p cusp ι)} (hφ : φ = φ') (hℓ : ℓ = ℓ')
    (h : IsWalk (φ • v) ℓ w) (h' : IsWalk (φ' • v) ℓ' w) : Arrow.mk φ ℓ h = Arrow.mk φ' ℓ' h' := by
  subst hφ hℓ
  rfl

/-- Two pairs of a symmetry and an edge path give the same equivariant arrow exactly when the
symmetries differ by the action of an element of the group and the paths are homotopic. -/
theorem Arrow.mk_eq_mk_iff {v w : ModularVertex G p cusp ι} {φ φ' : orderNormalizer G C}
    {ℓ ℓ' : List (ModularVertex G p cusp ι)} {h : IsWalk (φ • v) ℓ w}
    {h' : IsWalk (φ' • v) ℓ' w} :
    Arrow.mk φ ℓ h = Arrow.mk φ' ℓ' h' ↔
      (∃ g : G, ∀ c : C, (φ' : Equiv.Perm C) c = g • (φ : Equiv.Perm C) c) ∧
        Homotopic (φ • v :: ℓ) (φ' • v :: ℓ') :=
  Quotient.eq

/-- Every equivariant arrow is the class of a pair of a symmetry and an edge path. -/
theorem Arrow.exists_eq_mk {v w : ModularVertex G p cusp ι} (f : Arrow v w) :
    ∃ (φ : orderNormalizer G C) (ℓ : List (ModularVertex G p cusp ι))
      (h : IsWalk (φ • v) ℓ w), f = Arrow.mk φ ℓ h := by
  induction f using Quotient.inductionOn with
  | _ x => exact ⟨x.1.1, x.1.2, x.2, rfl⟩

/-- The equivariant arrow of an edge path from `a` to `b`: the class of the path, with the
trivial mapping class. -/
def pathHom {a b : ModularVertex G p cusp ι} (ℓ : List (ModularVertex G p cusp ι))
    (h : IsWalk a ℓ b) : a ⟶ b :=
  Arrow.mk 1 ℓ (by rwa [one_smul])

/-- Equal lists of vertices give the same arrow, whatever the proofs that they are edge paths from
`a` to `b`. -/
theorem pathHom_congr {a b : ModularVertex G p cusp ι} {ℓ ℓ' : List (ModularVertex G p cusp ι)}
    (hℓ : ℓ = ℓ') (h : IsWalk a ℓ b) (h' : IsWalk a ℓ' b) : pathHom ℓ h = pathHom ℓ' h' :=
  Arrow.mk_congr rfl hℓ _ _

/-- The arrow of the constant path is the identity. -/
theorem pathHom_nil (a : ModularVertex G p cusp ι) : pathHom [] (isWalk_nil.2 rfl) = 𝟙 a :=
  rfl

/-- The arrow of a path followed by a path is the composite of their arrows. -/
theorem pathHom_comp {a b c : ModularVertex G p cusp ι} {ℓ m : List (ModularVertex G p cusp ι)}
    (h : IsWalk a ℓ b) (h' : IsWalk b m c) :
    pathHom ℓ h ≫ pathHom m h' = pathHom (ℓ ++ m) (h.append h') := by
  refine (Arrow.mk_comp_mk 1 1 ℓ m _ _).trans (Arrow.mk_congr (mul_one 1) ?_ _ _)
  simp

/-- Two edge paths with the same ends have the same arrow exactly when they are homotopic. -/
theorem pathHom_eq_iff {a b : ModularVertex G p cusp ι} {ℓ ℓ' : List (ModularVertex G p cusp ι)}
    {h : IsWalk a ℓ b} {h' : IsWalk a ℓ' b} :
    pathHom ℓ h = pathHom ℓ' h' ↔ Homotopic (a :: ℓ) (a :: ℓ') := by
  unfold pathHom
  rw [Arrow.mk_eq_mk_iff, one_smul]
  exact ⟨fun h => h.2, fun h => ⟨⟨1, fun c => (one_smul G _).symm⟩, h⟩⟩

/-- The arrow of the constant path between equal vertices is `eqToHom` of their equality. -/
theorem pathHom_eq_eqToHom {a b : ModularVertex G p cusp ι} (e : a = b) :
    pathHom [] (isWalk_nil.2 e) = eqToHom e := by
  subst e
  rfl

/-- The arrow of an equality `a = a'` followed by the arrow of an edge path from `a'` is the arrow
of the same path, read from `a`. -/
theorem eqToHom_comp_pathHom {a a' b : ModularVertex G p cusp ι}
    {ℓ : List (ModularVertex G p cusp ι)} (e : a = a') (h : IsWalk a' ℓ b) :
    eqToHom e ≫ pathHom ℓ h = pathHom ℓ (e ▸ h) := by
  subst e
  exact Category.id_comp _

/-- The arrow of an edge path to `b` followed by the arrow of an equality `b = b'` is the arrow of
the same path, read to `b'`. -/
theorem pathHom_comp_eqToHom {a b b' : ModularVertex G p cusp ι}
    {ℓ : List (ModularVertex G p cusp ι)} (h : IsWalk a ℓ b) (e : b = b') :
    pathHom ℓ h ≫ eqToHom e = pathHom ℓ (e ▸ h) := by
  subst e
  exact Category.comp_id _

/-- The edge path through one edge. -/
theorem isWalk_singleton {a b : ModularVertex G p cusp ι} (h : a.Adj b) : IsWalk a [b] b :=
  isWalk_cons.2 ⟨h, isWalk_nil.2 rfl⟩

/-! ### Simple connectivity -/

/-- The isomorphism of the groupoid of equivariant arrows given by a diagonal exchange: the
arrow of the edge that it spans. -/
noncomputable def flipIso {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i) :
    T.modularVertex ≅ T'.modularVertex :=
  (Groupoid.isoEquivHom _ _).symm
    (pathHom [T'.modularVertex] (isWalk_singleton ⟨T, T', i, hf, rfl, rfl⟩))

/-- The isomorphism given by a diagonal exchange is, as an arrow, the arrow of the edge path through
the one edge that the exchange spans. -/
theorem flipIso_hom {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i) :
    (flipIso hf).hom = pathHom [T'.modularVertex] (isWalk_singleton ⟨T, T', i, hf, rfl, rfl⟩) :=
  rfl

/-- The arrow of an edge path that starts with a diagonal exchange. -/
theorem pathHom_cons {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i)
    {b : ModularVertex G p cusp ι} {ℓ : List (ModularVertex G p cusp ι)}
    (h : IsWalk T'.modularVertex ℓ b) :
    pathHom (T'.modularVertex :: ℓ) (isWalk_cons.2 ⟨⟨T, T', i, hf, rfl, rfl⟩, h⟩) =
      (flipIso hf).hom ≫ pathHom ℓ h :=
  (pathHom_comp (isWalk_singleton ⟨T, T', i, hf, rfl, rfl⟩) h).symm

/-- The arrows of the diagonal exchanges, with the identities for the re-indexings, satisfy the
relations of the diagonal exchanges: these are the homotopies across the faces of the modular
complex. -/
theorem flipRelations_flipIso [IsFareyAction G C] [DecidableEq ι] :
    FlipRelations (fun T : IdealTriangulation G p cusp ι => T.modularVertex)
      (fun _ _ _ hf => flipIso hf)
      (fun T T' α hα => eqToIso (by rw [hα, modularVertex_reindex])) where
  re_trans T T' T'' α β h h' h'' := by
    ext
    simp
  flip_symm T T' i h h' := by
    ext
    rw [Iso.trans_hom, flipIso_hom, flipIso_hom, pathHom_comp, Iso.refl_hom, ← pathHom_nil,
      pathHom_eq_iff]
    exact Homotopic.of_isMove (Or.inl ⟨_, _, ⟨T, T', i, h, rfl, rfl⟩, rfl, rfl⟩) [] []
  flip_reindex T T' U U' i α h hU hU' h' := by
    subst hU hU'
    ext
    rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, flipIso_hom, flipIso_hom,
      eqToHom_comp_pathHom, pathHom_comp_eqToHom]
    exact pathHom_congr (by rw [modularVertex_reindex]) _ _
  flip_distant T T₁ T₂ T₁₂ i k h₁ h₂ h₁₂ h₂₁ hne hd := by
    ext
    rw [Iso.trans_hom, Iso.trans_hom, flipIso_hom, flipIso_hom, flipIso_hom, flipIso_hom,
      pathHom_comp, pathHom_comp, pathHom_eq_iff]
    exact Homotopic.of_isMove (Or.inr (Or.inl ⟨_, _, _, _,
      ⟨T, T₁, T₂, T₁₂, k, i, hne, hd.cornerCount_eq_zero.2, hd.cornerCount_eq_zero.1, h₁, h₂,
        h₁₂, h₂₁, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩)) [] []
  flip_pentagon T T₁ T₂ T₂₁ P P' i k p₁ p₂ p₃ p₄ p₅ h₁ h₂ h₁₂ h₂₁ hP h₃ hne hp := by
    subst hP
    ext
    rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, flipIso_hom,
      flipIso_hom, flipIso_hom, flipIso_hom, flipIso_hom, pathHom_comp_eqToHom, pathHom_comp,
      pathHom_comp, pathHom_comp]
    rw [pathHom_eq_iff, modularVertex_reindex]
    exact (Homotopic.of_isMove (Or.inr (Or.inr ⟨_, _, _, _, _,
      ⟨T, T₂, T₁, T₂₁, P, i, k, Equiv.swap i k, hne.symm, hp.cornerCount_add_cornerCount, h₂, h₁,
        h₂₁, h₁₂, h₃, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩)) [] []).symm

/-- On a surface with finitely many edges the modular complex is simply connected: two edge
paths with the same ends are homotopic. -/
theorem IsWalk.homotopic [Finite ι] {a b : ModularVertex G p cusp ι}
    {ℓ ℓ' : List (ModularVertex G p cusp ι)} (h : IsWalk a ℓ b) (h' : IsWalk a ℓ' b) :
    Homotopic (a :: ℓ) (a :: ℓ') := by
  classical
  obtain ⟨T₀, rfl⟩ := a.exists_eq
  obtain ⟨T₁, rfl⟩ := b.exists_eq
  have := T₀.isFareyAction
  obtain ⟨Φ, ⟨hΦ1, hΦ2, hΦ3⟩, -⟩ := existsUnique_holonomy
    (flipRelations_flipIso (G := G) (p := p) (cusp := cusp) (ι := ι))
  have key : ∀ (ℓ : List (ModularVertex G p cusp ι)) (T T' : IdealTriangulation G p cusp ι)
      (h : IsWalk T.modularVertex ℓ T'.modularVertex), pathHom ℓ h = (Φ T T').hom := by
    intro ℓ
    induction ℓ with
    | nil =>
      intro T T' h
      obtain ⟨α, hα⟩ := modularVertex_eq_iff.1 (isWalk_nil.1 h)
      rw [hΦ3 T T' α hα]
      exact pathHom_eq_eqToHom (isWalk_nil.1 h)
    | cons x ℓ ih =>
      intro T T' h
      obtain ⟨⟨U, U', i, hf, hU, rfl⟩, h2⟩ := isWalk_cons.1 h
      obtain ⟨α, rfl⟩ := modularVertex_eq_iff.1 hU.symm
      rw [← hΦ1 T (T.reindex α) T', ← hΦ1 (T.reindex α) U' T', hΦ3 T (T.reindex α) α rfl,
        hΦ2 _ _ i hf, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, ← ih U' T' h2,
        ← pathHom_cons hf h2, eqToHom_comp_pathHom]
  exact pathHom_eq_iff.1 ((key ℓ T₀ T₁ h).trans (key ℓ' T₀ T₁ h').symm)

/-- On a surface with finitely many edges the modular complex is connected: any two vertices
are joined by an edge path. -/
theorem exists_isWalk [Finite ι] (a b : ModularVertex G p cusp ι) :
    ∃ ℓ : List (ModularVertex G p cusp ι), IsWalk a ℓ b := by
  obtain ⟨T, rfl⟩ := a.exists_eq
  obtain ⟨T', rfl⟩ := b.exists_eq
  have := T.isFareyAction
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T T'
  have key : ∀ U : IdealTriangulation G p cusp ι,
      Relation.ReflTransGen (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T U →
      ∃ ℓ : List (ModularVertex G p cusp ι), IsWalk T.modularVertex ℓ U.modularVertex := by
    intro U hU
    induction hU with
    | refl => exact ⟨[], isWalk_nil.2 rfl⟩
    | tail _ hbc ih =>
      obtain ⟨ℓ, hℓ⟩ := ih
      obtain ⟨i, hf⟩ := hbc
      exact ⟨ℓ ++ [_], hℓ.append (isWalk_singleton ⟨_, _, i, hf, rfl, rfl⟩)⟩
  obtain ⟨ℓ, hℓ⟩ := key _ hα
  rw [modularVertex_reindex] at hℓ
  exact ⟨ℓ, hℓ⟩

/-- On a surface with finitely many edges an equivariant arrow is determined by its mapping
class: two pairs of a symmetry and an edge path give the same arrow exactly when the symmetries
differ by the action of an element of the group. -/
theorem Arrow.mk_eq_mk_iff_of_finite [Finite ι] {v w : ModularVertex G p cusp ι}
    {φ φ' : orderNormalizer G C} {ℓ ℓ' : List (ModularVertex G p cusp ι)}
    {h : IsWalk (φ • v) ℓ w} {h' : IsWalk (φ' • v) ℓ' w} :
    Arrow.mk φ ℓ h = Arrow.mk φ' ℓ' h' ↔
      ∃ g : G, ∀ c : C, (φ' : Equiv.Perm C) c = g • (φ : Equiv.Perm C) c := by
  rw [Arrow.mk_eq_mk_iff]
  refine ⟨fun h => h.1, fun hg => ⟨hg, ?_⟩⟩
  obtain ⟨g, hg⟩ := hg
  have e : φ' • v = φ • v := smul_eq_smul_of_forall_apply_eq_smul hg v
  rw [e] at h' ⊢
  exact h.homotopic h'

end ModularVertex

/-! ### Objects and morphisms of the modular groupoid -/

namespace modularComplexGroupoid

open ModularVertex

/-- Every object of the modular groupoid is the orbit of its representative vertex. -/
theorem objMk_vertex (O : modularComplexGroupoid G p cusp ι) : objMk (vertex O) = O :=
  Quotient.out_eq (s := MulAction.orbitRel (orderNormalizer G C) (ModularVertex G p cusp ι)) O

/-- Two vertices give the same object of the modular groupoid exactly when a symmetry of the
Farey set carries one to the other. -/
theorem objMk_eq_objMk_iff {v w : ModularVertex G p cusp ι} :
    objMk v = objMk w ↔ ∃ φ : orderNormalizer G C, φ • v = w := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := Quotient.exact h
    exact ⟨φ⁻¹, by rw [← hφ, inv_smul_smul]⟩
  · rintro ⟨φ, rfl⟩
    exact (Quotient.sound (MulAction.mem_orbit v φ)).symm

/-- A symmetry of the Farey set carries any vertex to the representative of its orbit. -/
theorem exists_smul_eq_vertex (v : ModularVertex G p cusp ι) :
    ∃ φ : orderNormalizer G C, φ • v = vertex (objMk v) :=
  objMk_eq_objMk_iff.1 (objMk_vertex (objMk v)).symm

/-- Equal data give equal morphisms of the modular groupoid. -/
theorem homMk_congr {O O' : modularComplexGroupoid G p cusp ι} {φ φ' : orderNormalizer G C}
    {ℓ ℓ' : List (ModularVertex G p cusp ι)} (hφ : φ = φ') (hℓ : ℓ = ℓ')
    (h : IsWalk (φ • vertex O) ℓ (vertex O')) (h' : IsWalk (φ' • vertex O) ℓ' (vertex O')) :
    homMk φ ℓ h = homMk φ' ℓ' h' := by
  subst hφ hℓ
  rfl

/-- Every morphism of the modular groupoid is given by a symmetry and an edge path. -/
theorem exists_eq_homMk {O O' : modularComplexGroupoid G p cusp ι} (f : O ⟶ O') :
    ∃ (φ : orderNormalizer G C) (ℓ : List (ModularVertex G p cusp ι))
      (h : IsWalk (φ • vertex O) ℓ (vertex O')), f = homMk φ ℓ h := by
  obtain ⟨φ, ℓ, h, hf⟩ := Arrow.exists_eq_mk f.hom
  exact ⟨φ, ℓ, h, InducedCategory.hom_ext hf⟩

/-- Two pairs of a symmetry and an edge path give the same morphism of the modular groupoid
exactly when the symmetries differ by the action of an element of the group and the paths are
homotopic. -/
theorem homMk_eq_homMk_iff {O O' : modularComplexGroupoid G p cusp ι} {φ φ' : orderNormalizer G C}
    {ℓ ℓ' : List (ModularVertex G p cusp ι)} {h : IsWalk (φ • vertex O) ℓ (vertex O')}
    {h' : IsWalk (φ' • vertex O) ℓ' (vertex O')} :
    homMk φ ℓ h = homMk φ' ℓ' h' ↔
      (∃ g : G, ∀ c : C, (φ' : Equiv.Perm C) c = g • (φ : Equiv.Perm C) c) ∧
        Homotopic (φ • vertex O :: ℓ) (φ' • vertex O :: ℓ') :=
  ⟨fun e => Arrow.mk_eq_mk_iff.1 (congrArg InducedCategory.Hom.hom e),
    fun e => InducedCategory.hom_ext (Arrow.mk_eq_mk_iff.2 e)⟩

/-- On a surface with finitely many edges, two pairs of a symmetry and an edge path give the
same morphism of the modular groupoid exactly when the symmetries differ by the action of an
element of the group. -/
theorem homMk_eq_homMk_iff_of_finite [Finite ι] {O O' : modularComplexGroupoid G p cusp ι}
    {φ φ' : orderNormalizer G C} {ℓ ℓ' : List (ModularVertex G p cusp ι)}
    {h : IsWalk (φ • vertex O) ℓ (vertex O')} {h' : IsWalk (φ' • vertex O) ℓ' (vertex O')} :
    homMk φ ℓ h = homMk φ' ℓ' h' ↔
      ∃ g : G, ∀ c : C, (φ' : Equiv.Perm C) c = g • (φ : Equiv.Perm C) c :=
  ⟨fun e => Arrow.mk_eq_mk_iff_of_finite.1 (congrArg InducedCategory.Hom.hom e),
    fun e => InducedCategory.hom_ext (Arrow.mk_eq_mk_iff_of_finite.2 e)⟩

end modularComplexGroupoid

end FareySet
