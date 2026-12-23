import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# Two successive Mayer–Vietoris connecting morphisms anticommute

Let a subspace `Y` of a space be covered in two ways by two open sets, `Y = A ∪ B = A' ∪ B'`,
and let `Q` be the intersection of the four sets.  There are two ways to go from the homology
of `Y` in degree `n + 2` to the homology of `Q` in degree `n` by two Mayer–Vietoris connecting
morphisms: through `A ∩ B`, which is covered by its intersections with `A'` and `B'`, and
through `A' ∩ B'`, which is covered by its intersections with `A` and `B`.  The two composites
differ by the sign `-1` (`SingularHomology.IsMayerVietorisSquare.δ_comp_δ_anticomm`, and
`SingularHomology.IsDoubleCover.doubleBoundary_symm` for the double boundary on elements).

The proof is formal.  Exchanging the two pieces of a Mayer–Vietoris square changes the sign of
its connecting morphism (`SingularHomology.IsMayerVietorisSquare.δ_symm`), because the
Mayer–Vietoris short exact sequences of the two squares are isomorphic by the identity on the
chains of the intersection, the exchange of the two summands, and minus the identity on the
chains of the union.  By naturality of the connecting morphism, both composites can be computed
through the decomposition of `Y` into `A ∩ A'` and `B ∪ B'`, whose intersection is covered by
`A ∩ A' ∩ B` and `A ∩ A' ∩ B'` (`SingularHomology.IsMayerVietorisSquare.δ_comp_δ_eq_of_subset`);
the two covers enter this description symmetrically, except that the last two pieces come in
the opposite order.

## Main results

* `SingularHomology.IsUnionSquare.δ_symm`, `SingularHomology.IsMayerVietorisSquare.δ_symm`:
  exchanging the two pieces changes the sign of the connecting morphism.
* `SingularHomology.isMayerVietorisSquare_of_subset`: four subsets `P ⊆ A, B ⊆ Y` with `A`,
  `B` open, `A ∩ B ⊆ P` and `Y ⊆ A ∪ B` form a Mayer–Vietoris square.
* `SingularHomology.IsMayerVietorisSquare.δ_comp_δ_anticomm`: anticommutativity, for
  coefficients in any abelian category.
* `SingularHomology.IsCoverSquare.bd_symm`, `SingularHomology.IsDoubleCover.doubleBoundary_symm`,
  `SingularHomology.IsDoubleCover.spaceDoubleBoundary_symm`: the same for the connecting maps of
  squares of subsets and for the double boundary, on elements.
* `SingularHomology.IsDoubleCover.doubleBoundary_map_symm`,
  `SingularHomology.IsDoubleCover.spaceDoubleBoundary_map_symm`: a continuous map that sends the
  first cover of a double cover into the second cover of another, and the second into the
  first, anticommutes with the double boundaries.
-/

universe w v u t

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

namespace SingularHomology

section UnionSquare

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {P A B T : SSet.{w}} {iA : P ⟶ A} {iB : P ⟶ B} {jA : A ⟶ T} {jB : B ⟶ T}

/-- In a union square of simplicial sets the map from the intersection to the first piece is
injective on simplices. -/
theorem IsUnionSquare.injective_iA (h : IsUnionSquare iA iB jA jB) (n : ℕ) :
    Function.Injective (iA.app (op ⦋n⦌)) := by
  intro p p' hpp'
  apply h.injective_iB n
  apply h.injective_jB n
  rw [← h.comm_apply n p, ← h.comm_apply n p', hpp']

/-- A union square of simplicial sets with its two pieces exchanged is a union square. -/
theorem IsUnionSquare.symm (h : IsUnionSquare iA iB jA jB) : IsUnionSquare iB iA jB jA where
  comm := h.comm.symm
  injective_iB := h.injective_iA
  injective_jA := h.injective_jB
  injective_jB := h.injective_jA
  exists_of_eq n b a hba := by
    obtain ⟨p, hp₁, hp₂⟩ := h.exists_of_eq n a b hba.symm
    exact ⟨p, hp₂, hp₁⟩
  exists_or n t := (h.exists_or n t).symm

/-- The morphism from the Mayer–Vietoris short complex of a union square of simplicial sets to
that of the square with the two pieces exchanged: the identity on the chains of the
intersection, the exchange of the two summands, and minus the identity on the chains of the
union. -/
noncomputable def IsUnionSquare.shortComplexSymm (h : IsUnionSquare iA iB jA jB) :
    h.shortComplex R ⟶ h.symm.shortComplex R where
  τ₁ := 𝟙 _
  τ₂ := biprod.lift biprod.snd biprod.fst
  τ₃ := -𝟙 _
  comm₁₂ := by
    show 𝟙 _ ≫ biprod.lift (SSet.chainComplexMap iB R) (SSet.chainComplexMap iA R)
      = biprod.lift (SSet.chainComplexMap iA R) (SSet.chainComplexMap iB R)
        ≫ biprod.lift biprod.snd biprod.fst
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [Category.id_comp, biprod.lift_fst, Category.assoc, biprod.lift_fst, biprod.lift_snd]
    · rw [Category.id_comp, biprod.lift_snd, Category.assoc, biprod.lift_snd, biprod.lift_fst]
  comm₂₃ := by
    show biprod.lift biprod.snd biprod.fst
        ≫ biprod.desc (SSet.chainComplexMap jB R) (-SSet.chainComplexMap jA R)
      = biprod.desc (SSet.chainComplexMap jA R) (-SSet.chainComplexMap jB R) ≫ (-𝟙 _)
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc_assoc, ← Category.assoc, biprod.hom_ext_iff (f := biprod.inl ≫ _)
        (g := biprod.inr) |>.mpr ⟨by simp, by simp⟩, biprod.inr_desc, Preadditive.comp_neg,
        Category.comp_id]
    · rw [biprod.inr_desc_assoc, ← Category.assoc, biprod.hom_ext_iff (f := biprod.inr ≫ _)
        (g := biprod.inl) |>.mpr ⟨by simp, by simp⟩, biprod.inl_desc, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.comp_id, neg_neg]

/-- **Exchanging the two pieces changes the sign of the Mayer–Vietoris connecting morphism**,
for union squares of simplicial sets. -/
theorem IsUnionSquare.δ_symm (h : IsUnionSquare iA iB jA jB) (n : ℕ) :
    h.symm.δ R n = -h.δ R n := by
  have key : h.δ R n ≫ HomologicalComplex.homologyMap (h.shortComplexSymm R).τ₁ n
      = HomologicalComplex.homologyMap (h.shortComplexSymm R).τ₃ (n + 1) ≫ h.symm.δ R n :=
    HomologicalComplex.HomologySequence.δ_naturality (h.shortComplexSymm R)
      (h.shortComplex_shortExact R) (h.symm.shortComplex_shortExact R) (n + 1) n rfl
  have e₁ : HomologicalComplex.homologyMap (h.shortComplexSymm R).τ₁ n = 𝟙 (P.homology R n) :=
    HomologicalComplex.homologyMap_id _ _
  have e₃ : HomologicalComplex.homologyMap (h.shortComplexSymm R).τ₃ (n + 1)
      = -𝟙 (T.homology R (n + 1)) :=
    (HomologicalComplex.homologyMap_neg _ _).trans
      (congrArg Neg.neg (HomologicalComplex.homologyMap_id _ _))
  have key' : h.δ R n ≫ 𝟙 (P.homology R n) = (-𝟙 (T.homology R (n + 1))) ≫ h.symm.δ R n :=
    (congrArg (fun φ : P.homology R n ⟶ P.homology R n => h.δ R n ≫ φ) e₁).symm.trans
      (key.trans (congrArg (fun φ : T.homology R (n + 1) ⟶ T.homology R (n + 1) =>
        φ ≫ h.symm.δ R n) e₃))
  rw [Category.comp_id, Preadditive.neg_comp, Category.id_comp] at key'
  exact neg_eq_iff_eq_neg.mp key'.symm

end UnionSquare

section Square

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {P A B Y : TopCat.{w}} {a : P ⟶ A} {b : P ⟶ B} {ja : A ⟶ Y} {jb : B ⟶ Y}

namespace IsMayerVietorisSquare

/-- In a Mayer–Vietoris square the map from the intersection to the second piece is an
embedding. -/
theorem isEmbedding_snd (h : IsMayerVietorisSquare a b ja jb) : Topology.IsEmbedding b.hom := by
  have e : jb.hom ∘ b.hom = ja.hom ∘ a.hom :=
    funext fun p => (congrArg (fun f : P ⟶ Y => f.hom p) h.w).symm
  rw [← Topology.IsEmbedding.of_comp_iff h.isEmbedding_right, e]
  exact h.isEmbedding_left.comp h.isEmbedding_fst

/-- A Mayer–Vietoris square with its two pieces exchanged is a Mayer–Vietoris square. -/
theorem symm (h : IsMayerVietorisSquare a b ja jb) : IsMayerVietorisSquare b a jb ja where
  w := h.w.symm
  isEmbedding_fst := h.isEmbedding_snd
  isEmbedding_left := h.isEmbedding_right
  isEmbedding_right := h.isEmbedding_left
  exists_of_eq y x hyx := by
    obtain ⟨p, hp₁, hp₂⟩ := h.exists_of_eq x y hyx.symm
    exact ⟨p, hp₂, hp₁⟩
  cover := (Set.union_comm _ _).trans h.cover

/-- **Exchanging the two pieces of a Mayer–Vietoris square changes the sign of the connecting
morphism.** -/
theorem δ_symm (h : IsMayerVietorisSquare a b ja jb) (n : ℕ) : h.symm.δ R n = -h.δ R n := by
  have hle : smallSubcomplex Y {Set.range jb.hom, Set.range ja.hom} ≤
      smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom} :=
    le_of_eq (congrArg (smallSubcomplex Y) (Set.pair_comm _ _))
  have hι : SSet.Subcomplex.homOfLE hle ≫
      (smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom}).ι =
      (smallSubcomplex Y {Set.range jb.hom, Set.range ja.hom}).ι := rfl
  have hl : rangeMapLeft jb ja ≫ SSet.Subcomplex.homOfLE hle = rangeMapRight ja jb := by
    rw [← cancel_mono (smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom}).ι,
      Category.assoc, hι, rangeMapLeft_ι, rangeMapRight_ι]
  have hr : rangeMapRight jb ja ≫ SSet.Subcomplex.homOfLE hle = rangeMapLeft ja jb := by
    rw [← cancel_mono (smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom}).ι,
      Category.assoc, hι, rangeMapRight_ι, rangeMapLeft_ι]
  have h1 := h.symm.isUnionSquare.δ_naturality R h.isUnionSquare.symm (𝟙 _) (𝟙 _) (𝟙 _)
    (SSet.Subcomplex.homOfLE hle) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (hl.trans (Category.id_comp _).symm) (hr.trans (Category.id_comp _).symm) n
  rw [SSet.homologyMap_id, Category.comp_id, h.isUnionSquare.δ_symm R n] at h1
  have h2 : (h.symm.smallIso R (n + 1)).inv ≫
      SSet.homologyMap (SSet.Subcomplex.homOfLE hle) R (n + 1) = (h.smallIso R (n + 1)).inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv, smallIso_hom, smallIso_hom, ← SSet.homologyMap_comp,
      hι]
  show (h.symm.smallIso R (n + 1)).inv ≫ h.symm.isUnionSquare.δ R n =
    -((h.smallIso R (n + 1)).inv ≫ h.isUnionSquare.δ R n)
  rw [h1, ← Category.assoc, h2, Preadditive.comp_neg]

end IsMayerVietorisSquare

end Square

section Subsets

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {X : Type w} [TopologicalSpace X]

/-- Subsets `P ⊆ A`, `P ⊆ B`, `A ⊆ Y`, `B ⊆ Y` of a space, with `A` and `B` open, `A ∩ B ⊆ P`
and `Y ⊆ A ∪ B`, form a Mayer–Vietoris square of subspaces: `Y` is the union of the open sets
`A` and `B`, and `P` is their intersection. -/
theorem isMayerVietorisSquare_of_subset {P A B Y : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hPA : P ⊆ A) (hPB : P ⊆ B) (hAY : A ⊆ Y) (hBY : B ⊆ Y) (hP : A ∩ B ⊆ P)
    (hY : Y ⊆ A ∪ B) :
    IsMayerVietorisSquare (subspaceInclusion hPA) (subspaceInclusion hPB)
      (subspaceInclusion hAY) (subspaceInclusion hBY) := by
  obtain rfl : P = A ∩ B := Set.Subset.antisymm (Set.subset_inter hPA hPB) hP
  obtain rfl : Y = A ∪ B := Set.Subset.antisymm hY (Set.union_subset hAY hBY)
  exact isMayerVietorisSquare_of_isOpen hA hB

namespace IsMayerVietorisSquare

/-- In a Mayer–Vietoris square of subspaces, the intersection of the two pieces is contained in
the subspace at the corner of the square. -/
theorem inter_subset {P A B Y : Set X} {hPA : P ⊆ A} {hPB : P ⊆ B} {hAY : A ⊆ Y} {hBY : B ⊆ Y}
    (h : IsMayerVietorisSquare (subspaceInclusion hPA) (subspaceInclusion hPB)
      (subspaceInclusion hAY) (subspaceInclusion hBY)) : A ∩ B ⊆ P := by
  rintro x ⟨hxA, hxB⟩
  obtain ⟨p, hp, -⟩ := h.exists_of_eq ⟨x, hxA⟩ ⟨x, hxB⟩ rfl
  have e : (p : X) = x := congrArg Subtype.val hp
  exact e ▸ p.2

/-- In a Mayer–Vietoris square of subspaces, the two pieces cover the large subspace. -/
theorem subset_union {P A B Y : Set X} {hPA : P ⊆ A} {hPB : P ⊆ B} {hAY : A ⊆ Y} {hBY : B ⊆ Y}
    (h : IsMayerVietorisSquare (subspaceInclusion hPA) (subspaceInclusion hPB)
      (subspaceInclusion hAY) (subspaceInclusion hBY)) : Y ⊆ A ∪ B := by
  intro y hy
  have hc : (⟨y, hy⟩ : Y) ∈ interior (Set.range (subspaceInclusion hAY).hom) ∪
      interior (Set.range (subspaceInclusion hBY).hom) := by
    rw [h.cover]
    trivial
  rcases hc with hc | hc
  · obtain ⟨a, ha⟩ := interior_subset hc
    have e : (a : X) = y := congrArg Subtype.val ha
    exact Or.inl (e ▸ a.2)
  · obtain ⟨b, hb⟩ := interior_subset hc
    have e : (b : X) = y := congrArg Subtype.val hb
    exact Or.inr (e ▸ b.2)

/-- **Two successive Mayer–Vietoris connecting morphisms, in terms of a second pair of
decompositions.**  Let `Y = A ∪ B = A' ∪ B'` with all four sets open, and let `P = A ∩ B` and
`Q = A ∩ B ∩ A' ∩ B'`.  The composite of the connecting morphism of `Y = A ∪ B` with that of
`P = (P ∩ A') ∪ (P ∩ B')` is the composite of the connecting morphism of
`Y = (A ∩ A') ∪ (B ∪ B')` with that of the decomposition of `(A ∩ A') ∩ (B ∪ B')` into
`A ∩ A' ∩ B` and `A ∩ A' ∩ B'`.  The latter composite sees the pairs `(A, B)` and `(A', B')`
symmetrically, except for the order of the last two pieces. -/
theorem δ_comp_δ_eq_of_subset {A B A' B' Y P PA PB Q W V E E₁ E₂ : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hA' : IsOpen A') (hB' : IsOpen B') (hY' : Y ⊆ A' ∪ B')
    {iPA : P ⊆ A} {iPB : P ⊆ B} {iAY : A ⊆ Y} {iBY : B ⊆ Y}
    (h₁ : IsMayerVietorisSquare (subspaceInclusion iPA) (subspaceInclusion iPB)
      (subspaceInclusion iAY) (subspaceInclusion iBY))
    {jQA : Q ⊆ PA} {jQB : Q ⊆ PB} {jAP : PA ⊆ P} {jBP : PB ⊆ P}
    (h₂ : IsMayerVietorisSquare (subspaceInclusion jQA) (subspaceInclusion jQB)
      (subspaceInclusion jAP) (subspaceInclusion jBP))
    (hPA : PA = P ∩ A') (hPB : PB = P ∩ B')
    {kEW : E ⊆ W} {kEV : E ⊆ V} {kWY : W ⊆ Y} {kVY : V ⊆ Y}
    (hκ : IsMayerVietorisSquare (subspaceInclusion kEW) (subspaceInclusion kEV)
      (subspaceInclusion kWY) (subspaceInclusion kVY))
    {lQ₁ : Q ⊆ E₁} {lQ₂ : Q ⊆ E₂} {l₁E : E₁ ⊆ E} {l₂E : E₂ ⊆ E}
    (hl : IsMayerVietorisSquare (subspaceInclusion lQ₁) (subspaceInclusion lQ₂)
      (subspaceInclusion l₁E) (subspaceInclusion l₂E))
    (hW : W = A ∩ A') (hV : V = B ∪ B') (hE₁ : E₁ = W ∩ B) (hE₂ : E₂ = W ∩ B') (n : ℕ) :
    h₁.δ R (n + 1) ≫ h₂.δ R n = hκ.δ R (n + 1) ≫ hl.δ R n := by
  subst hPA hPB hE₁ hE₂ hW hV
  -- the decomposition of `Y` into `A` and `B ∪ B'`, and of their intersection `Z`
  have hAV : IsMayerVietorisSquare
      (subspaceInclusion (Set.inter_subset_left : A ∩ (B ∪ B') ⊆ A))
      (subspaceInclusion (Set.inter_subset_right : A ∩ (B ∪ B') ⊆ B ∪ B'))
      (subspaceInclusion iAY) (subspaceInclusion kVY) :=
    isMayerVietorisSquare_of_subset hA (hB.union hB') _ _ _ _ (le_refl _)
      fun y hy => (h₁.subset_union hy).imp id Or.inl
  have hQ₁ : Q ⊆ A ∩ B ∩ A' := fun x hx => ⟨⟨iPA (jQA hx).1, iPB (jQA hx).1⟩, (jQA hx).2⟩
  have hQ₂ : Q ⊆ A ∩ B' := fun x hx => ⟨iPA (jQB hx).1, (jQB hx).2⟩
  have h₁Z : A ∩ B ∩ A' ⊆ A ∩ (B ∪ B') := fun x hx => ⟨hx.1.1, Or.inl hx.1.2⟩
  have h₂Z : A ∩ B' ⊆ A ∩ (B ∪ B') := fun x hx => ⟨hx.1, Or.inr hx.2⟩
  have hZ : IsMayerVietorisSquare (subspaceInclusion hQ₁) (subspaceInclusion hQ₂)
      (subspaceInclusion h₁Z) (subspaceInclusion h₂Z) := by
    refine isMayerVietorisSquare_of_subset ((hA.inter hB).inter hA') (hA.inter hB') _ _ _ _
      (fun x hx => h₂.inter_subset
        ⟨⟨h₁.inter_subset hx.1.1, hx.1.2⟩, ⟨h₁.inter_subset hx.1.1, hx.2.2⟩⟩) fun x hx => ?_
    rcases hx.2 with hxB | hxB'
    · rcases hY' (iAY hx.1) with hxA' | hxB'
      · exact Or.inl ⟨⟨hx.1, hxB⟩, hxA'⟩
      · exact Or.inr ⟨hx.1, hxB'⟩
    · exact Or.inr ⟨hx.1, hxB'⟩
  have hPZ : P ⊆ A ∩ (B ∪ B') := fun x hx => ⟨iPA hx, Or.inl (iPB hx)⟩
  have hEZ : E ⊆ A ∩ (B ∪ B') := fun x hx => ⟨(kEW hx).1, kEV hx⟩
  -- four squares of naturality
  have n₁ := h₁.δ_naturality R hAV (subspaceInclusion hPZ) (𝟙 _)
    (subspaceInclusion (Set.subset_union_left : B ⊆ B ∪ B')) (𝟙 _) rfl rfl rfl rfl (n + 1)
  have n₂ := hκ.δ_naturality R hAV (subspaceInclusion hEZ)
    (subspaceInclusion (Set.inter_subset_left : A ∩ A' ⊆ A)) (𝟙 _) (𝟙 _) rfl rfl rfl rfl (n + 1)
  have hA₁ : P ∩ A' ⊆ A ∩ B ∩ A' := fun x hx => ⟨⟨iPA hx.1, iPB hx.1⟩, hx.2⟩
  have hB₂ : P ∩ B' ⊆ A ∩ B' := fun x hx => ⟨iPA hx.1, hx.2⟩
  have hE₁ : A ∩ A' ∩ B ⊆ A ∩ B ∩ A' := fun x hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩
  have hE₂ : A ∩ A' ∩ B' ⊆ A ∩ B' := fun x hx => ⟨hx.1.1, hx.2⟩
  have n₃ := h₂.δ_naturality R hZ (𝟙 _) (subspaceInclusion hA₁) (subspaceInclusion hB₂)
    (subspaceInclusion hPZ) rfl rfl rfl rfl n
  have n₄ := hl.δ_naturality R hZ (𝟙 _) (subspaceInclusion hE₁) (subspaceInclusion hE₂)
    (subspaceInclusion hEZ) rfl rfl rfl rfl n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at n₁ n₂
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at n₃ n₄
  rw [n₃, n₄, ← Category.assoc, ← Category.assoc, n₁, n₂]

/-- **Two successive Mayer–Vietoris connecting morphisms anticommute.**  Let
`Y = A ∪ B = A' ∪ B'` with all four sets open, `P = A ∩ B`, `P' = A' ∩ B'` and
`Q = A ∩ B ∩ A' ∩ B'`.  The composite `H_(n+2)(Y) ⟶ H_(n+1)(P) ⟶ H_n(Q)` of the connecting
morphism of `Y = A ∪ B` with that of `P = (P ∩ A') ∪ (P ∩ B')` is minus the composite
`H_(n+2)(Y) ⟶ H_(n+1)(P') ⟶ H_n(Q)` of the connecting morphism of `Y = A' ∪ B'` with that of
`P' = (P' ∩ A) ∪ (P' ∩ B)`. -/
theorem δ_comp_δ_anticomm {A B A' B' Y P PA PB P' PA' PB' Q : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hA' : IsOpen A') (hB' : IsOpen B')
    {iPA : P ⊆ A} {iPB : P ⊆ B} {iAY : A ⊆ Y} {iBY : B ⊆ Y}
    (h₁ : IsMayerVietorisSquare (subspaceInclusion iPA) (subspaceInclusion iPB)
      (subspaceInclusion iAY) (subspaceInclusion iBY))
    {jQA : Q ⊆ PA} {jQB : Q ⊆ PB} {jAP : PA ⊆ P} {jBP : PB ⊆ P}
    (h₂ : IsMayerVietorisSquare (subspaceInclusion jQA) (subspaceInclusion jQB)
      (subspaceInclusion jAP) (subspaceInclusion jBP))
    {iPA' : P' ⊆ A'} {iPB' : P' ⊆ B'} {iAY' : A' ⊆ Y} {iBY' : B' ⊆ Y}
    (h₁' : IsMayerVietorisSquare (subspaceInclusion iPA') (subspaceInclusion iPB')
      (subspaceInclusion iAY') (subspaceInclusion iBY'))
    {jQA' : Q ⊆ PA'} {jQB' : Q ⊆ PB'} {jAP' : PA' ⊆ P'} {jBP' : PB' ⊆ P'}
    (h₂' : IsMayerVietorisSquare (subspaceInclusion jQA') (subspaceInclusion jQB')
      (subspaceInclusion jAP') (subspaceInclusion jBP'))
    (hPA : PA = P ∩ A') (hPB : PB = P ∩ B') (hPA' : PA' = P' ∩ A) (hPB' : PB' = P' ∩ B)
    (n : ℕ) :
    h₁'.δ R (n + 1) ≫ h₂'.δ R n = -(h₁.δ R (n + 1) ≫ h₂.δ R n) := by
  have hκ : IsMayerVietorisSquare
      (subspaceInclusion (Set.inter_subset_left : A ∩ A' ∩ (B ∪ B') ⊆ A ∩ A'))
      (subspaceInclusion (Set.inter_subset_right : A ∩ A' ∩ (B ∪ B') ⊆ B ∪ B'))
      (subspaceInclusion (Set.inter_subset_left.trans iAY : A ∩ A' ⊆ Y))
      (subspaceInclusion (Set.union_subset iBY iBY' : B ∪ B' ⊆ Y)) := by
    refine isMayerVietorisSquare_of_subset (hA.inter hA') (hB.union hB') _ _ _ _ (le_refl _)
      fun y hy => ?_
    rcases h₁.subset_union hy with hyA | hyB
    · rcases h₁'.subset_union hy with hyA' | hyB'
      · exact Or.inl ⟨hyA, hyA'⟩
      · exact Or.inr (Or.inr hyB')
    · exact Or.inr (Or.inl hyB)
  have hQA : Q ⊆ A ∩ A' := fun x hx =>
    ⟨iPA (jAP (jQA hx)), (hPA ▸ jQA hx : x ∈ P ∩ A').2⟩
  have hQ₁ : Q ⊆ A ∩ A' ∩ B := fun x hx => ⟨hQA hx, iPB (jAP (jQA hx))⟩
  have hQ₂ : Q ⊆ A ∩ A' ∩ B' := fun x hx => ⟨hQA hx, (hPB ▸ jQB hx : x ∈ P ∩ B').2⟩
  have h₁E : A ∩ A' ∩ B ⊆ A ∩ A' ∩ (B ∪ B') := fun x hx => ⟨hx.1, Or.inl hx.2⟩
  have h₂E : A ∩ A' ∩ B' ⊆ A ∩ A' ∩ (B ∪ B') := fun x hx => ⟨hx.1, Or.inr hx.2⟩
  have hl : IsMayerVietorisSquare (subspaceInclusion hQ₁) (subspaceInclusion hQ₂)
      (subspaceInclusion h₁E) (subspaceInclusion h₂E) := by
    refine isMayerVietorisSquare_of_subset ((hA.inter hA').inter hB) ((hA.inter hA').inter hB')
      _ _ _ _ (fun x hx => ?_) fun x hx => hx.2.imp (fun h => ⟨hx.1, h⟩) fun h => ⟨hx.1, h⟩
    have hxP : x ∈ P := h₁.inter_subset ⟨hx.1.1.1, hx.1.2⟩
    exact h₂.inter_subset ⟨hPA ▸ ⟨hxP, hx.1.1.2⟩, hPB ▸ ⟨hxP, hx.2.2⟩⟩
  have e := δ_comp_δ_eq_of_subset R hA hB hA' hB' h₁'.subset_union h₁ h₂ hPA hPB hκ hl rfl rfl
    rfl rfl n
  have e' := δ_comp_δ_eq_of_subset R hA' hB' hA hB h₁.subset_union h₁' h₂' hPA' hPB' hκ hl.symm
    (Set.inter_comm A A') (Set.union_comm B B') rfl rfl n
  rw [e, e', hl.δ_symm, Preadditive.comp_neg]

end IsMayerVietorisSquare

end Subsets

section Cover

variable {X : Type w} [TopologicalSpace X] {R : Type*} [CommRing R]
  (M : ModuleCat.{max w t} R)

/-- **Exchanging the two pieces of a square of subsets changes the sign of the connecting
map.** -/
theorem IsCoverSquare.bd_symm {Q A B S : Set X} (h : IsCoverSquare Q A B S) (k : ℕ) :
    h.symm.bd M k = -h.bd M k :=
  congrArg ModuleCat.Hom.hom (h.isMayerVietorisSquare.δ_symm M k)

namespace IsDoubleCover

variable {Q A B A' B' S : Set X}

/-- **The double boundary changes sign when the two covers are exchanged.**  For two covers
`S = A ∪ B = A' ∪ B'` by two open sets, the double boundary `H_(k+2)(S) → H_k(Q)` through
`A' ∩ B'` is minus the double boundary through `A ∩ B`. -/
theorem doubleBoundary_symm (h : IsDoubleCover Q A B A' B' S) (k : ℕ) :
    h.symm.doubleBoundary M k = -h.doubleBoundary M k :=
  congrArg ModuleCat.Hom.hom (IsMayerVietorisSquare.δ_comp_δ_anticomm M h.isOpen_left
    h.isOpen_right h.isOpen_left' h.isOpen_right' h.first.isMayerVietorisSquare
    h.second.isMayerVietorisSquare h.symm.first.isMayerVietorisSquare
    h.symm.second.isMayerVietorisSquare rfl rfl rfl rfl k)

/-- **A map that exchanges the two covers anticommutes with the double boundary.**  If a
continuous map sends the sets `A`, `B` of the first cover of a double cover into the sets `C'`,
`D'` of the second cover of another double cover, and the sets `A'`, `B'` into `C`, `D`, then
the double boundary of the image of a class is minus the image of its double boundary. -/
theorem doubleBoundary_map_symm {X₂ : Type w} [TopologicalSpace X₂] {Q₂ C D C' D' S₂ : Set X₂}
    (h : IsDoubleCover Q A B A' B' S) (h₂ : IsDoubleCover Q₂ C D C' D' S₂) (f : C(X, X₂))
    (hA : Set.MapsTo f A C') (hB : Set.MapsTo f B D') (hA' : Set.MapsTo f A' C)
    (hB' : Set.MapsTo f B' D) (k : ℕ) (x : subspaceHomology M S (k + 2)) :
    h₂.doubleBoundary M k
        (subspaceHomologyMap M f (h.first.mapsTo_union h₂.symm.first hA hB) (k + 2) x) =
      -subspaceHomologyMap M f (h.mapsTo h₂.symm hA hB hA' hB') k (h.doubleBoundary M k x) := by
  rw [← h.doubleBoundary_map M h₂.symm f hA hB hA' hB' k x, h₂.doubleBoundary_symm M k,
    LinearMap.neg_apply, neg_neg]

/-- **The double boundary of a space changes sign when the two covers are exchanged.** -/
theorem spaceDoubleBoundary_symm (h : IsDoubleCover Q A B A' B' Set.univ) (k : ℕ) :
    h.symm.spaceDoubleBoundary M k = -h.spaceDoubleBoundary M k := by
  ext x
  rw [spaceDoubleBoundary_apply, h.doubleBoundary_symm M k, LinearMap.neg_apply,
    LinearMap.neg_apply, spaceDoubleBoundary_apply]

/-- **A map that exchanges the two covers of a space anticommutes with the double boundary.**
If a continuous map between spaces with double covers sends the sets `A`, `B` of the first cover
of the source into the sets `C'`, `D'` of the second cover of the target, and the sets `A'`,
`B'` into `C`, `D`, then the double boundary of the image of a class of the space is minus the
image of its double boundary. -/
theorem spaceDoubleBoundary_map_symm {X₂ : Type w} [TopologicalSpace X₂]
    {Q₂ C D C' D' : Set X₂} (h : IsDoubleCover Q A B A' B' Set.univ)
    (h₂ : IsDoubleCover Q₂ C D C' D' Set.univ) (f : C(X, X₂)) (hA : Set.MapsTo f A C')
    (hB : Set.MapsTo f B D') (hA' : Set.MapsTo f A' C) (hB' : Set.MapsTo f B' D) (k : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{max w t} R) (k + 2)).obj M).obj (TopCat.of X)) :
    h₂.spaceDoubleBoundary M k
        ((((singularHomologyFunctor (ModuleCat.{max w t} R) (k + 2)).obj M).map
          (TopCat.ofHom f)).hom x) =
      -subspaceHomologyMap M f (h.mapsTo h₂.symm hA hB hA' hB') k
        (h.spaceDoubleBoundary M k x) := by
  rw [← h.spaceDoubleBoundary_map M h₂.symm f hA hB hA' hB' k x,
    h₂.spaceDoubleBoundary_symm M k, LinearMap.neg_apply, neg_neg]

end IsDoubleCover

end Cover

end SingularHomology
