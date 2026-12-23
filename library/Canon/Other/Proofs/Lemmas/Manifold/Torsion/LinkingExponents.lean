import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentChar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagExponents
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TriangulationComplex

/-!
# Linking exponents of simplicial cells off a link

Let a complex with simplicial cells map to the complement of a link. The linking cocycles give
each pair of nested cells an exponent vector, the value on a path between their centres in the
larger cell, additive along nested triples. At the character with the values `exp (2 u i)` on
the meridians the cellular complex of lifts along arcs is, up to sign, the complex of faces
twisted by these exponents, times the value of the exponent of the arcs.

In the same way the cocycles give values of pairs of points in a family of simply connected
regions, and a facet loop is then the exponent between two marked points of the region up to a
coboundary.

## Main results

* `Canon.CellularChainComplex.exists_sign_torsion_eq_addChar`
* `Canon.Link.exists_linkingExponents`
* `Canon.Link.exists_linkingValues`
* `Canon.Link.apply_loop_eq_exponentChar`
* `Canon.Link.exists_sign_torsion_eq_linkingExponents`
-/

noncomputable section

open Set Topology Complex

namespace Canon

namespace IsSimplicialCells

variable {V : Type} [Fintype V] [LinearOrder V] {X : Type} [TopologicalSpace X]
  [CWComplex (univ : Set X)] [T2Space X] {h : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}

/-- The centres of a cell and of one of its faces are joined by a path in the closed cell. -/
theorem exists_path_of_subset (hs : IsSimplicialCells h face) {r s : Σ n, Cell X n}
    (hrs : face r.1 r.2 ⊆ face s.1 s.2) :
    ∃ γ : Path (cellCenter s.1 s.2) (cellCenter r.1 r.2),
      range γ ⊆ RelCWComplex.closedCell s.1 s.2 := by
  have hsc := hs.isSimplyConnected_closedCell s.2
  have hj := hsc.isPathConnected.joinedIn _
    ((hs.cellCenter_mem_closedCell_iff s.2 s.2).2 subset_rfl) _
    ((hs.cellCenter_mem_closedCell_iff s.2 r.2).2 hrs)
  exact ⟨hj.somePath, range_subset_iff.2 hj.somePath_mem⟩

/-- The closed cell of a face lies in that of the cell. -/
theorem closedCell_subset_of_subset (hs : IsSimplicialCells h face) {r s : Σ n, Cell X n}
    (hrs : face r.1 r.2 ⊆ face s.1 s.2) :
    RelCWComplex.closedCell r.1 r.2 ⊆ RelCWComplex.closedCell s.1 s.2 :=
  (image_subset_image_iff hs.injective).1 (by
    rw [hs.image_closedCell, hs.image_closedCell]
    exact closedSimplex_mono hrs)

/-- The simplicial incidence numbers of the cells, as coefficients of faces, square to zero. -/
theorem isSquareZero_simplexIncidence [Fintype (Σ n, Cell X n)]
    (hs : IsSimplicialCells h face) :
    BasedChainComplex.IsSquareZero (fun a : Σ n, Cell X n => a.1)
      fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2) := by
  classical
  intro r s hdeg
  rw [← hs.simplexIncidence_cells_sum_mul r s]
  refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
  by_contra h0
  obtain ⟨v, hv, e⟩ := exists_erase_of_simplexIncidence_ne_zero (left_ne_zero_of_mul h0)
  have h1 := congrArg Finset.card e
  rw [Finset.card_erase_of_mem hv, hs.card_face, hs.card_face] at h1
  refine ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
  show t.1 = r.1 + 1
  omega

end IsSimplicialCells

namespace CellularChainComplex

variable {V : Type} [Fintype V] [LinearOrder V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {h : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}
  {x : X} {P : MaximalAbelianCover X x} (K : CellularChainComplex P)

/-- When a character takes the loop of a facet to the value of an exponent `g` changed by the
coboundary of `c`, the cellular complex is acyclic exactly when the complex of faces twisted by
`g` is, and then its torsion is, up to sign, that one times the value at the alternating sum of
`c`. -/
theorem exists_sign_torsion_eq_addChar [Fintype (Σ n, Cell X n)] (hs : IsSimplicialCells h face)
    (x₀ : P.proj ⁻¹' {x})
    (arc : ∀ a : Σ n, Cell X n, Path.Homotopic.Quotient x (cellCenter a.1 a.2))
    (hlift : ∀ i j, (K.lift i j).center =
      P.isQuotientCoveringMap.isCoveringMap.monodromy (arc ⟨i, K.order i j⟩) x₀)
    {F : Type} [Field F] (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F)
    {G : Type*} [AddCommGroup G] (E : AddChar G Fˣ) (g : (Σ n, Cell X n) → (Σ n, Cell X n) → G)
    (c : (Σ n, Cell X n) → G)
    (hg : ∀ n (b : Cell X n) (a : Cell X (n + 1)), face n b ⊆ face (n + 1) a →
      ∀ γ : Path (cellCenter (n + 1) a) (cellCenter n b),
        range γ ⊆ RelCWComplex.closedCell (n + 1) a →
          φ (MonoidAlgebra.of ℤ _ (Abelianization.of (FundamentalGroup.fromPath
              (((arc ⟨n + 1, a⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                (arc ⟨n, b⟩).symm)))) =
            (E (g ⟨n, b⟩ ⟨n + 1, a⟩ + c ⟨n + 1, a⟩ - c ⟨n, b⟩) : F))
    (ha : BasedChainComplex.IsSquareZero (fun a : Σ n, Cell X n => a.1)
      (BasedChainComplex.twist (fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2))
        fun r s => E (g r s))) :
    ((K.complex.baseChange φ).IsAcyclic ↔ (BasedChainComplex.ofFaces _ _ ha).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (hK : (K.complex.baseChange φ).IsAcyclic)
        (hF : (BasedChainComplex.ofFaces _ _ ha).IsAcyclic),
        hK.torsion = ((ε : ℤ) : F) *
          E (∑ s : Σ n, Cell X n, (-1 : ℤ) ^ s.1 • c s) * hF.torsion := by
  have h₁ : BasedChainComplex.IsSquareZero (fun a : Σ n, Cell X n => a.1)
      (BasedChainComplex.twist (fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2))
        fun r s => E (g r s + c s - c r) : _ → _ → F) :=
    hs.isSquareZero_twist arc φ _ fun n b a hba γ hγ => (hg n b a hba γ hγ).symm
  obtain ⟨hiffK, ε₁, hε₁⟩ := K.exists_sign_torsion_eq_twist hs x₀ arc hlift φ
    (fun r s => E (g r s + c s - c r)) (fun n b a hba γ hγ => (hg n b a hba γ hγ).symm) h₁
  obtain ⟨hiff, ε₂, hε₂⟩ := BasedChainComplex.exists_sign_torsion_ofFaces_lift E g c ha h₁
  refine ⟨hiffK.trans hiff.symm, ε₁ * ε₂, fun hK hF => ?_⟩
  have h := hε₂ hF (hiff.1 hF)
  rw [hε₁ hK (hiff.1 hF)] at h
  have hsq : ((ε₁ : ℤ) : F) * (ε₁ : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [Units.val_mul, Int.cast_mul]
  linear_combination ((ε₁ : ℤ) : F) * h - hK.torsion * hsq

end CellularChainComplex

namespace Link

variable (L : Link)

section Paths

variable {X : Type} [TopologicalSpace X] (j : C(X, ↥(L.sphereImage)ᶜ)) {x a b : X}

/-- The linking vector of a loop made of two paths from the base point and a path between their
ends. -/
theorem angleHom_map_loop (p : Path x a) (γ : Path a b) (q : Path x b)
    (i : Fin L.numComponents) :
    (L.angleHom (j x) (FundamentalGroup.map j x (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((p.trans γ).trans q.symm))))).toAdd i =
      L.linkingCocycle i (Hurewicz.pathSimplex (p.map j.continuous)) +
        L.linkingCocycle i (Hurewicz.pathSimplex (γ.map j.continuous)) -
        L.linkingCocycle i (Hurewicz.pathSimplex (q.map j.continuous)) := by
  show (L.angleHom (j x) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((p.trans γ).trans q.symm).map j.continuous)))).toAdd i = _
  rw [← linkingCocycle_loop, Path.map_trans, Path.map_trans, ← Path.map_symm,
    linkingCocycle_trans, linkingCocycle_trans, linkingCocycle_symm, sub_eq_add_neg]

/-- A character with the values `exp (2 u i)` on the meridians takes such a loop to the value of
its linking vector. -/
theorem apply_loop_eq_exponentChar {u : Fin L.numComponents → ℂ}
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* ℂ}
    (hφ : ∀ γ, φ (MonoidAlgebra.of ℤ _ (Abelianization.of γ)) =
      exp (2 * ∑ i, ((L.angleHom (j x) (FundamentalGroup.map j x γ)).toAdd i : ℂ) * u i))
    (p : Path x a) (γ : Path a b) (q : Path x b) :
    φ (MonoidAlgebra.of ℤ _ (Abelianization.of (FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk γ)).trans
        (Path.Homotopic.Quotient.mk q).symm)))) =
      (exponentChar u fun i => L.linkingCocycle i (Hurewicz.pathSimplex (p.map j.continuous)) +
        L.linkingCocycle i (Hurewicz.pathSimplex (γ.map j.continuous)) -
        L.linkingCocycle i (Hurewicz.pathSimplex (q.map j.continuous)) : ℂ) := by
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, hφ, coe_exponentChar]
  simp only [angleHom_map_loop]

/-- On a family of simply connected regions whose intersections are path connected the linking
cocycles give values `W` of pairs of points, minus their values on any path in a common region,
additive on triangles. -/
theorem exists_linkingValues {Y : Type} [TopologicalSpace Y] (j : C(Y, ↥(L.sphereImage)ᶜ))
    {κ : Type*} (C : κ → Set Y) (hC : ∀ f, IsSimplyConnected (C f))
    (hjoin : ∀ f f', ∀ x ∈ C f ∩ C f', ∀ y ∈ C f ∩ C f', JoinedIn (C f ∩ C f') x y) :
    ∃ W : Y → Y → Fin L.numComponents → ℤ,
      (∀ f {x y} (γ : Path x y), range γ ⊆ C f →
        ∀ i, W x y i = -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map j.continuous))) ∧
      ∀ f, ∀ x ∈ C f, ∀ y ∈ C f, ∀ z ∈ C f, W x y + W y z = W x z := by
  classical
  have hpath : ∀ {x y}, (∃ f, x ∈ C f ∧ y ∈ C f) →
      ∃ γ : Path x y, ∃ f, range γ ⊆ C f := fun {x y} ⟨f, hx, hy⟩ =>
    have hj := (hC f).isPathConnected.joinedIn x hx y hy
    ⟨hj.somePath, f, range_subset_iff.2 hj.somePath_mem⟩
  let W : Y → Y → Fin L.numComponents → ℤ := fun x y i =>
    if h : ∃ f, x ∈ C f ∧ y ∈ C f then
      -L.linkingCocycle i (Hurewicz.pathSimplex ((hpath h).choose.map j.continuous)) else 0
  have hW : ∀ f {x y} (γ : Path x y), range γ ⊆ C f →
      ∀ i, W x y i = -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map j.continuous)) := by
    intro f x y γ hγ i
    have h : ∃ f, x ∈ C f ∧ y ∈ C f := ⟨f, hγ ⟨0, γ.source⟩, hγ ⟨1, γ.target⟩⟩
    obtain ⟨f₀, h₀⟩ := (hpath h).choose_spec
    have hj := hjoin f f₀ x ⟨hγ ⟨0, γ.source⟩, h₀ ⟨0, Path.source _⟩⟩ y
      ⟨hγ ⟨1, γ.target⟩, h₀ ⟨1, Path.target _⟩⟩
    have hmid := range_subset_iff.2 hj.somePath_mem
    simp only [W, dif_pos h]
    refine congrArg Neg.neg (L.linkingCocycle_homotopic i
      ((Path.Homotopic.Quotient.eq.1 ?_).map j))
    rw [PathClass.eq_of_range_subset (hC f₀) h₀ (hmid.trans inter_subset_right),
      PathClass.eq_of_range_subset (hC f) (hmid.trans inter_subset_left) hγ]
  refine ⟨W, hW, fun f x hx y hy z hz => funext fun i => ?_⟩
  have hγ := (hC f).isPathConnected.joinedIn x hx y hy
  have hδ := (hC f).isPathConnected.joinedIn y hy z hz
  rw [Pi.add_apply, hW f _ (range_subset_iff.2 hγ.somePath_mem),
    hW f _ (range_subset_iff.2 hδ.somePath_mem),
    hW f (hγ.somePath.trans hδ.somePath) (by
      rw [Path.trans_range]
      exact union_subset (range_subset_iff.2 hγ.somePath_mem)
        (range_subset_iff.2 hδ.somePath_mem)),
    Path.map_trans, linkingCocycle_trans, neg_add]

/-- With the values `W` of a region that holds the path, the marked points `a'` and `b'` and the
ends, the loop has the value of `W b' a'` up to the coboundary of the values from the ends to
their marks less the linking vectors of the arcs. -/
theorem apply_loop_eq_exponentChar_values {Y : Type} [TopologicalSpace Y]
    (jY : C(Y, ↥(L.sphereImage)ᶜ)) (incl : C(X, Y)) (hj : jY.comp incl = j) {R : Set Y}
    {W : Y → Y → Fin L.numComponents → ℤ}
    (hW : ∀ {y z} (δ : Path y z), range δ ⊆ R →
      ∀ i, W y z i = -L.linkingCocycle i (Hurewicz.pathSimplex (δ.map jY.continuous)))
    (hadd : ∀ y ∈ R, ∀ z ∈ R, ∀ w ∈ R, W y z + W z w = W y w)
    {u : Fin L.numComponents → ℂ}
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* ℂ}
    (hφ : ∀ γ, φ (MonoidAlgebra.of ℤ _ (Abelianization.of γ)) =
      exp (2 * ∑ i, ((L.angleHom (j x) (FundamentalGroup.map j x γ)).toAdd i : ℂ) * u i))
    (p : Path x a) (γ : Path a b) (q : Path x b) (hγ : range (incl ∘ γ) ⊆ R) {a' b' : Y}
    (ha : a' ∈ R) (hb : b' ∈ R) :
    φ (MonoidAlgebra.of ℤ _ (Abelianization.of (FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk γ)).trans
        (Path.Homotopic.Quotient.mk q).symm)))) =
      (exponentChar u (W b' a' +
        (W (incl b) b' -
          fun i => L.linkingCocycle i (Hurewicz.pathSimplex (q.map j.continuous))) -
        (W (incl a) a' -
          fun i => L.linkingCocycle i (Hurewicz.pathSimplex (p.map j.continuous)))) : ℂ) := by
  subst hj
  have hb₀ : incl b ∈ R := hγ ⟨1, by simp⟩
  have ha₀ : incl a ∈ R := hγ ⟨0, by simp⟩
  rw [L.apply_loop_eq_exponentChar (jY.comp incl) hφ]
  congr 2
  funext i
  have h := hW (γ.map incl.continuous) (by simpa [range_comp] using hγ) i
  have hwb : W b' b' = 0 := by simpa using hadd b' hb b' hb b' hb
  have hba : W b' a' = W b' (incl b) + W (incl b) (incl a) + W (incl a) a' := by
    rw [hadd _ hb _ hb₀ _ ha₀, hadd _ hb _ ha₀ _ ha]
  have h1 : W (incl b) (incl a) = -W (incl a) (incl b) := eq_neg_of_add_eq_zero_left <| by
    rw [hadd _ hb₀ _ ha₀ _ hb₀]
    simpa using hadd _ hb₀ _ hb₀ _ hb₀
  have h2 : W b' (incl b) = -W (incl b) b' := eq_neg_of_add_eq_zero_left <| by
    rw [hadd _ hb _ hb₀ _ hb, hwb]
  rw [hba, h1, h2]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  rw [show (γ.map (jY.comp incl).continuous) = (γ.map incl.continuous).map jY.continuous from
    (Path.map_map γ incl.continuous jY.continuous).symm]
  linarith

end Paths

variable {V : Type} [Fintype V] [LinearOrder V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {h : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}
  (j : C(X, ↥(L.sphereImage)ᶜ))

omit [RelCWComplex.Finite (univ : Set X)] in
/-- There are exponents of nested cells, additive along nested triples, that are the values of the
linking cocycles on all paths between the centres in the larger closed cell. -/
theorem exists_linkingExponents (hs : IsSimplicialCells h face) :
    ∃ g : (Σ n, Cell X n) → (Σ n, Cell X n) → Fin L.numComponents → ℤ,
      (∀ r s : Σ n, Cell X n, face r.1 r.2 ⊆ face s.1 s.2 →
        ∀ γ : Path (cellCenter s.1 s.2) (cellCenter r.1 r.2),
          range γ ⊆ RelCWComplex.closedCell s.1 s.2 →
            ∀ i, g r s i = L.linkingCocycle i (Hurewicz.pathSimplex (γ.map j.continuous))) ∧
      ∀ r t s : Σ n, Cell X n, face r.1 r.2 ⊆ face t.1 t.2 → face t.1 t.2 ⊆ face s.1 s.2 →
        g r t + g t s = g r s := by
  classical
  let g : (Σ n, Cell X n) → (Σ n, Cell X n) → Fin L.numComponents → ℤ := fun r s i =>
    if h : face r.1 r.2 ⊆ face s.1 s.2 then L.linkingCocycle i
      (Hurewicz.pathSimplex ((hs.exists_path_of_subset h).choose.map j.continuous)) else 0
  have hg : ∀ r s : Σ n, Cell X n, face r.1 r.2 ⊆ face s.1 s.2 →
      ∀ γ : Path (cellCenter s.1 s.2) (cellCenter r.1 r.2),
        range γ ⊆ RelCWComplex.closedCell s.1 s.2 →
          ∀ i, g r s i = L.linkingCocycle i (Hurewicz.pathSimplex (γ.map j.continuous)) :=
    fun r s hrs γ hγ i => by
      simp only [g, dif_pos hrs]
      exact L.linkingCocycle_homotopic i ((Path.Homotopic.Quotient.eq.1
        (PathClass.eq_of_range_subset (hs.isSimplyConnected_closedCell s.2)
          (hs.exists_path_of_subset hrs).choose_spec hγ)).map j)
  refine ⟨g, hg, fun r t s hrt hts => funext fun i => ?_⟩
  obtain ⟨γ, hγ⟩ := hs.exists_path_of_subset hrt
  obtain ⟨δ, hδ⟩ := hs.exists_path_of_subset hts
  have hδγ : range (δ.trans γ) ⊆ RelCWComplex.closedCell s.1 s.2 := by
    rw [Path.trans_range]
    exact union_subset hδ (hγ.trans (hs.closedCell_subset_of_subset hts))
  rw [Pi.add_apply, hg r t hrt γ hγ, hg t s hts δ hδ, hg r s (hrt.trans hts) _ hδγ,
    Path.map_trans, linkingCocycle_trans, add_comm]

omit [RelCWComplex.Finite (univ : Set X)] in
/-- Additive exponents twist the simplicial incidence numbers to coefficients squaring to zero. -/
theorem isSquareZero_twist_exponentChar [Fintype (Σ n, Cell X n)] (hs : IsSimplicialCells h face)
    {g : (Σ n, Cell X n) → (Σ n, Cell X n) → Fin L.numComponents → ℤ}
    (hadd : ∀ r t s : Σ n, Cell X n, face r.1 r.2 ⊆ face t.1 t.2 →
      face t.1 t.2 ⊆ face s.1 s.2 → g r t + g t s = g r s)
    (u : Fin L.numComponents → ℂ) :
    BasedChainComplex.IsSquareZero (fun a : Σ n, Cell X n => a.1)
      (BasedChainComplex.twist (fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2))
        fun r s => exponentChar u (g r s) : _ → _ → ℂ) := by
  refine hs.isSquareZero_simplexIncidence.twist fun r t t' s h₁ h₂ h₃ h₄ => ?_
  have key : ∀ {r s : Σ n, Cell X n}, simplexIncidence (face r.1 r.2) (face s.1 s.2) ≠ 0 →
      face r.1 r.2 ⊆ face s.1 s.2 := fun h0 => by
    obtain ⟨v, -, e⟩ := exists_erase_of_simplexIncidence_ne_zero h0
    exact e ▸ Finset.erase_subset _ _
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hadd r t s (key h₁) (key h₂),
    hadd r t' s (key h₃) (key h₄)]

variable {x : X} {P : MaximalAbelianCover X x} (K : CellularChainComplex P)

/-- At the character with the values `exp (2 u i)` on the meridians the cellular complex of the
lifts along the arcs is acyclic exactly when the complex of faces twisted by the linking exponents
is, and then its torsion is, up to sign, that one times the value at the linking vector of the
signed sum of the arcs. -/
theorem exists_sign_torsion_eq_linkingExponents [Fintype (Σ n, Cell X n)]
    (hs : IsSimplicialCells h face) (x₀ : P.proj ⁻¹' {x})
    (arc : ∀ a : Σ n, Cell X n, Path x (cellCenter a.1 a.2))
    (hlift : ∀ i j, (K.lift i j).center = P.isQuotientCoveringMap.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk (arc ⟨i, K.order i j⟩)) x₀)
    {g : (Σ n, Cell X n) → (Σ n, Cell X n) → Fin L.numComponents → ℤ}
    (hg : ∀ r s : Σ n, Cell X n, face r.1 r.2 ⊆ face s.1 s.2 →
      ∀ γ : Path (cellCenter s.1 s.2) (cellCenter r.1 r.2),
        range γ ⊆ RelCWComplex.closedCell s.1 s.2 →
          ∀ i, g r s i = L.linkingCocycle i (Hurewicz.pathSimplex (γ.map j.continuous)))
    {u : Fin L.numComponents → ℂ}
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* ℂ}
    (hφ : ∀ γ, φ (MonoidAlgebra.of ℤ _ (Abelianization.of γ)) =
      exp (2 * ∑ i, ((L.angleHom (j x) (FundamentalGroup.map j x γ)).toAdd i : ℂ) * u i))
    (ha : BasedChainComplex.IsSquareZero (fun a : Σ n, Cell X n => a.1)
      (BasedChainComplex.twist (fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2))
        fun r s => exponentChar u (g r s) : _ → _ → ℂ)) :
    ((K.complex.baseChange φ).IsAcyclic ↔ (BasedChainComplex.ofFaces _ _ ha).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (hK : (K.complex.baseChange φ).IsAcyclic)
        (hF : (BasedChainComplex.ofFaces _ _ ha).IsAcyclic),
        hK.torsion = ((ε : ℤ) : ℂ) *
          exponentChar u (fun i => ∑ s : Σ n, Cell X n, (-1 : ℤ) ^ s.1 *
            L.linkingCocycle i (Hurewicz.pathSimplex ((arc s).map j.continuous))) * hF.torsion := by
  have hsum : (fun i => ∑ s : Σ n, Cell X n, (-1 : ℤ) ^ s.1 *
      L.linkingCocycle i (Hurewicz.pathSimplex ((arc s).map j.continuous))) =
      ∑ s : Σ n, Cell X n, (-1 : ℤ) ^ s.1 •
        fun i => L.linkingCocycle i (Hurewicz.pathSimplex ((arc s).map j.continuous)) :=
    funext fun i => by simp [Finset.sum_apply]
  rw [hsum]
  refine K.exists_sign_torsion_eq_addChar hs x₀
    (fun a => Path.Homotopic.Quotient.mk (arc a)) hlift φ (exponentChar u) g
    (fun s i => L.linkingCocycle i (Hurewicz.pathSimplex ((arc s).map j.continuous)))
    (fun n b a hba γ hγ => ?_) ha
  rw [L.apply_loop_eq_exponentChar j hφ]
  congr 2
  funext i
  rw [Pi.sub_apply, Pi.add_apply, hg ⟨n, b⟩ ⟨n + 1, a⟩ hba γ hγ i]
  ring

end Link

end Canon

end
