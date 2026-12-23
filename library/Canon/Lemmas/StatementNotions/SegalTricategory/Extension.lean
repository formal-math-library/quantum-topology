/-
Cells on the strings of a Segal diagram from cells on the small simplices.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.Restriction

/-!
# Cells on all simplices from cells on small simplices

The data of a trifunctor out of a Segal diagram of bicategories are given on every simplex, and
agree with their restrictions to faces and degeneracies. Such data are determined by their values on
the smallest simplices, and every choice of these values extends:

* `StatementNotions.SegalTricategory.exists_composites`, `exists_units`: comparisons of composites and
  of identities, from their values on the triangles and on the points.
* `StatementNotions.SegalTricategory.exists_assocCells`, `exists_leftCells`, `exists_rightCells`: the
  modifications `ω`, `γ` and `δ`, from their values on the tetrahedra and on the edges.
-/

universe w v u uO w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Opposite CobordismLurie LabelledSimplex AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Simplicial

namespace StatementNotions.SegalTricategory

open Trifunctor

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}
  {comp : ∀ a b c : O, Arrow D a b × Arrow D b c ⥤ᵖ Arrow D a c}
  {id : ∀ a : O, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Arrow D a a}

section Faces

variable (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)

/-- The triangle on three vertices of a simplex. -/
def face₃ : triple (s.vert i) (s.vert j) (s.vert k) ⟶ s :=
  ⟨SimplexCategory.mkHom ⟨![i, j, k], Fin.monotone_iff_le_succ.2 fun x => match x with
    | 0 => ij
    | 1 => jk⟩, fun x => match x with
    | 0 | 1 | 2 => rfl⟩

/-- The tetrahedron on four vertices of a simplex. -/
def face₄ : quadruple (s.vert i) (s.vert j) (s.vert k) (s.vert l) ⟶ s :=
  ⟨SimplexCategory.mkHom ⟨![i, j, k, l], Fin.monotone_iff_le_succ.2 fun x => match x with
    | 0 => ij
    | 1 => jk
    | 2 => kl⟩, fun x => match x with
    | 0 | 1 | 2 | 3 => rfl⟩

/-- Restriction to a face of a face. -/
theorem map_op_eq_comp {r s t : LabelledSimplex O} (f : t ⟶ s) (g : r ⟶ t) (e : r ⟶ s)
    (h : ∀ i, pos e i = pos f (pos g i)) :
    (D.map e.op : D.obj (op s) ⥤ᵖ D.obj (op r)) = (D.map f.op).comp (D.map g.op) := by
  obtain rfl : e = g ≫ f := ext_pos h
  exact D.map_comp f.op g.op

/-- An arrow of a face is an arrow of the string. -/
theorem arrow_eq_comp {s t : LabelledSimplex O} (f : t ⟶ s) {i j : Fin (t.len + 1)} (ij : i ≤ j)
    {e : pair (t.vert i) (t.vert j) ⟶ s} (h₀ : pos e 0 = pos f i) (h₁ : pos e 1 = pos f j) :
    (D.map e.op : D.obj (op s) ⥤ᵖ _) = (D.map f.op).comp (arrow D t i j ij) :=
  map_op_eq_comp f _ e fun x => match x with
    | 0 => h₀
    | 1 => h₁

/-- Restriction to a face of the simplex on the vertices `θ 0`, …, `θ m`. -/
theorem restrict_comp_map {r s : LabelledSimplex O} {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    (g : r ⟶ ⟨m, s.vert ∘ θ⟩) (e : r ⟶ s) (h : ∀ i, pos e i = θ (pos g i)) :
    (restrict D s θ).comp (D.map g.op) = D.map e.op :=
  (map_op_eq_comp (⟨SimplexCategory.mkHom θ, fun _ => rfl⟩ : ⟨m, s.vert ∘ θ⟩ ⟶ s) g e h).symm

end Faces

variable (comp) in
/-- The comparisons of composites on all simplices. -/
abbrev Composites := ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
  tensorOf comp (arrow D s i j ij) (arrow D s j k jk) ⟶ arrow D s i k (ij.trans jk)

variable (id) in
/-- The comparisons of identities on all simplices. -/
abbrev Units := ∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)),
  identityOf id (D.obj (op s)) (s.vert i) ⟶ arrow D s i i le_rfl

section Transformations

variable {A B : Bicat.{w, v, u}} {R : B ⥤ᵖ A} {a b c : O}

private theorem exists_pullComposite {F : A ⥤ᵖ Arrow D a b} {G : A ⥤ᵖ Arrow D b c}
    {H : A ⥤ᵖ Arrow D a c} {F' : B ⥤ᵖ Arrow D a b} {G' : B ⥤ᵖ Arrow D b c}
    {H' : B ⥤ᵖ Arrow D a c} (hF : F' = R.comp F) (hG : G' = R.comp G) (hH : H' = R.comp H)
    (χ : tensorOf comp F G ⟶ H) (hχ : ∀ τ, Bicategory.IsEquivalence (χ.app τ)) :
    ∃ χ' : tensorOf comp F' G' ⟶ H', χ.preWhisker R ≍ χ' ∧
      (∀ {C : Bicat.{w, v, u}} (S : C ⥤ᵖ B), χ'.preWhisker S ≍ χ.preWhisker (S.comp R)) ∧
      ∀ τ, Bicategory.IsEquivalence (χ'.app τ) := by
  subst hF hG hH
  exact ⟨pullComposite R χ, preWhisker_heq_pullComposite R χ, fun S =>
    (preWhisker_heq (comp_tensorOf comp R F G).symm rfl
      (preWhisker_heq_pullComposite R χ).symm S).trans (preWhisker_preWhisker χ S R),
    fun τ => hχ _⟩

/-- Comparisons of composites on the triangles extend to all simplices. -/
theorem exists_composites (χ₀ : ∀ a b c, tensorOf comp (arrow D (triple a b c) 0 1)
      (arrow D (triple a b c) 1 2) ⟶ arrow D (triple a b c) 0 2)
    (hχ : ∀ a b c τ, Bicategory.IsEquivalence ((χ₀ a b c).app τ)) :
    ∃ χ : Composites comp, (∀ s i j k ij jk τ, Bicategory.IsEquivalence
        ((χ s (i := i) (j := j) (k := k) ij jk).app τ)) ∧
      ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
        {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k),
        (χ ⟨m, s.vert ∘ θ⟩ ij jk).preWhisker (restrict D s θ) ≍
          χ s (θ.monotone ij) (θ.monotone jk) := by
  have h (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :=
    exists_pullComposite (R := D.map (face₃ s ij jk).op)
      (F' := arrow D s i j ij) (G' := arrow D s j k jk) (H' := arrow D s i k (ij.trans jk))
      (arrow_eq_comp (face₃ s ij jk) (i := 0) (j := 1) _ rfl rfl)
      (arrow_eq_comp (face₃ s ij jk) (i := 1) (j := 2) _ rfl rfl)
      (arrow_eq_comp (face₃ s ij jk) (i := 0) (j := 2) _ rfl rfl) (χ₀ _ _ _) (hχ _ _ _)
  choose χ h₁ h₂ h₃ using @h
  refine ⟨χ, fun s i j k ij jk τ => h₃ s ij jk τ, fun s m θ i j k ij jk => ?_⟩
  refine (h₂ _ ij jk (restrict D s θ)).trans (.trans ?_ (h₁ s (θ.monotone ij) (θ.monotone jk)))
  exact congr_arg_heq (fun R => (χ₀ (s.vert (θ i)) (s.vert (θ j)) (s.vert (θ k))).preWhisker R)
    (restrict_comp_map θ (face₃ ⟨m, s.vert ∘ θ⟩ ij jk) (face₃ s (θ.monotone ij) (θ.monotone jk))
      fun x => match x with
        | 0 | 1 | 2 => rfl)

private theorem exists_pullIdentity {H : A ⥤ᵖ Arrow D a a} {H' : B ⥤ᵖ Arrow D a a}
    (hH : H' = R.comp H) (ι : identityOf id A a ⟶ H)
    (hι : ∀ τ, Bicategory.IsEquivalence (ι.app τ)) :
    ∃ ι' : identityOf id B a ⟶ H', ι.preWhisker R ≍ ι' ∧
      (∀ {C : Bicat.{w, v, u}} (S : C ⥤ᵖ B), ι'.preWhisker S ≍ ι.preWhisker (S.comp R)) ∧
      ∀ τ, Bicategory.IsEquivalence (ι'.app τ) := by
  subst hH
  exact ⟨pullIdentity R ι, preWhisker_heq_pullIdentity R ι, fun S =>
    (preWhisker_heq (comp_identityOf id R).symm rfl
      (preWhisker_heq_pullIdentity R ι).symm S).trans (preWhisker_preWhisker ι S R),
    fun τ => hι _⟩

/-- Comparisons of identities on the points extend to all simplices. -/
theorem exists_units (ι₀ : ∀ a, identityOf id (D.obj (op (point a))) a ⟶ arrow D (point a) 0 0)
    (hι : ∀ a τ, Bicategory.IsEquivalence ((ι₀ a).app τ)) :
    ∃ ι : Units id, (∀ s i τ, Bicategory.IsEquivalence ((ι s i).app τ)) ∧
      ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) (i : Fin (m + 1)),
        (ι ⟨m, s.vert ∘ θ⟩ i).preWhisker (restrict D s θ) ≍ ι s (θ i) := by
  have h (s : LabelledSimplex O) (i : Fin (s.len + 1)) :=
    exists_pullIdentity (R := D.map (s.vertex i).op) (H' := arrow D s i i le_rfl)
      (arrow_eq_comp (s.vertex i) (i := 0) (j := 0) _ rfl rfl) (ι₀ _) (hι _)
  choose ι h₁ h₂ h₃ using h
  refine ⟨ι, fun s i τ => h₃ s i τ, fun s m θ i => ?_⟩
  refine (h₂ _ i (restrict D s θ)).trans (.trans ?_ (h₁ s (θ i)))
  exact congr_arg_heq (fun R => (ι₀ (s.vert (θ i))).preWhisker R)
    (restrict_comp_map θ (vertex ⟨m, s.vert ∘ θ⟩ i) (s.vertex (θ i)) fun _ => rfl)

end Transformations

variable (associator : ∀ a b c d : O,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d))
  (leftUnitor : ∀ a b : O,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Arrow D a b)))
  (rightUnitor : ∀ a b : O,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Arrow D a b)))

section Cells

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B] {R : B ⥤ᵖ A}
  {a b c d : O}

section Associativity

variable {F₀₁ : A ⥤ᵖ Arrow D a b} {F₁₂ : A ⥤ᵖ Arrow D b c} {F₂₃ : A ⥤ᵖ Arrow D c d}
  {F₀₂ : A ⥤ᵖ Arrow D a c} {F₁₃ : A ⥤ᵖ Arrow D b d} {F₀₃ : A ⥤ᵖ Arrow D a d}
  (χ₀₁₂ : tensorOf comp F₀₁ F₁₂ ⟶ F₀₂) (χ₀₂₃ : tensorOf comp F₀₂ F₂₃ ⟶ F₀₃)
  (χ₁₂₃ : tensorOf comp F₁₂ F₂₃ ⟶ F₁₃) (χ₀₁₃ : tensorOf comp F₀₁ F₁₃ ⟶ F₀₃)

/-- The cells `ω` at three composable arrows. -/
abbrev AssocCellAt (τ : A) :=
  assocApp associator (F₀₁.obj τ) (F₁₂.obj τ) (F₂₃.obj τ) ≫
      compHom comp (𝟙 (F₀₁.obj τ)) (χ₁₂₃.app τ) ≫ χ₀₁₃.app τ ≅
    compHom comp (χ₀₁₂.app τ) (𝟙 (F₂₃.obj τ)) ≫ χ₀₂₃.app τ

/-- Naturality of the cells `ω`. -/
def AssocNaturalAt (ω : ∀ τ, AssocCellAt associator χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃ τ) : Prop :=
  ∀ {τ τ' : A} (g : τ ⟶ τ'),
    compHom comp (compHom comp (F₀₁.map g) (F₁₂.map g)) (F₂₃.map g) ◁ (ω τ').hom ≫
        (pasteNat (compNat comp (χ₀₁₂.naturality g) (idNat (F₂₃.map g))) (χ₀₂₃.naturality g)).hom =
      (pasteNat (assocNat associator (F₀₁.map g) (F₁₂.map g) (F₂₃.map g))
        (pasteNat (compNat comp (idNat (F₀₁.map g)) (χ₁₂₃.naturality g))
          (χ₀₁₃.naturality g))).hom ≫ (ω τ).hom ▷ F₀₃.map g

variable {χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃}

/-- The restriction of the cells `ω`. -/
theorem exists_pullAssoc {F'₀₁ : B ⥤ᵖ Arrow D a b} {F'₁₂ : B ⥤ᵖ Arrow D b c}
    {F'₂₃ : B ⥤ᵖ Arrow D c d} {F'₀₂ : B ⥤ᵖ Arrow D a c} {F'₁₃ : B ⥤ᵖ Arrow D b d}
    {F'₀₃ : B ⥤ᵖ Arrow D a d} (h₀₁ : F'₀₁ = R.comp F₀₁) (h₁₂ : F'₁₂ = R.comp F₁₂)
    (h₂₃ : F'₂₃ = R.comp F₂₃) (h₀₂ : F'₀₂ = R.comp F₀₂) (h₁₃ : F'₁₃ = R.comp F₁₃)
    (h₀₃ : F'₀₃ = R.comp F₀₃) {χ'₀₁₂ : tensorOf comp F'₀₁ F'₁₂ ⟶ F'₀₂}
    {χ'₀₂₃ : tensorOf comp F'₀₂ F'₂₃ ⟶ F'₀₃} {χ'₁₂₃ : tensorOf comp F'₁₂ F'₂₃ ⟶ F'₁₃}
    {χ'₀₁₃ : tensorOf comp F'₀₁ F'₁₃ ⟶ F'₀₃} (h₀₁₂ : χ₀₁₂.preWhisker R ≍ χ'₀₁₂)
    (h₀₂₃ : χ₀₂₃.preWhisker R ≍ χ'₀₂₃) (h₁₂₃ : χ₁₂₃.preWhisker R ≍ χ'₁₂₃)
    (h₀₁₃ : χ₀₁₃.preWhisker R ≍ χ'₀₁₃)
    {ω : ∀ τ, AssocCellAt associator χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃ τ}
    (hω : AssocNaturalAt associator χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃ ω) :
    ∃ ω' : ∀ τ, AssocCellAt associator χ'₀₁₂ χ'₀₂₃ χ'₁₂₃ χ'₀₁₃ τ,
      AssocNaturalAt associator χ'₀₁₂ χ'₀₂₃ χ'₁₂₃ χ'₀₁₃ ω' ∧ ∀ τ, ω (R.obj τ) ≍ ω' τ := by
  subst h₀₁ h₁₂ h₂₃ h₀₂ h₁₃ h₀₃
  obtain rfl := eq_of_heq ((preWhisker_heq_pullComposite R χ₀₁₂).symm.trans h₀₁₂)
  obtain rfl := eq_of_heq ((preWhisker_heq_pullComposite R χ₀₂₃).symm.trans h₀₂₃)
  obtain rfl := eq_of_heq ((preWhisker_heq_pullComposite R χ₁₂₃).symm.trans h₁₂₃)
  obtain rfl := eq_of_heq ((preWhisker_heq_pullComposite R χ₀₁₃).symm.trans h₀₁₃)
  exact ⟨fun τ => ω (R.obj τ), fun g => hω (R.map g), fun _ => .rfl⟩

end Associativity

section Units

variable {F : A ⥤ᵖ Arrow D a b} {E : A ⥤ᵖ Arrow D a a} {E' : A ⥤ᵖ Arrow D b b}
  (χ : tensorOf comp E F ⟶ F) (ι : identityOf id A a ⟶ E)
  (χ' : tensorOf comp F E' ⟶ F) (ι' : identityOf id A b ⟶ E')

/-- The cells `γ` at an arrow. -/
abbrev LeftCellAt (τ : A) :=
  compHom comp (ι.app τ) (𝟙 (F.obj τ)) ≫ χ.app τ ≅ lApp leftUnitor (F.obj τ)

/-- Naturality of the cells `γ`. -/
def LeftNaturalAt (γ : ∀ τ, LeftCellAt leftUnitor χ ι τ) : Prop :=
  ∀ {τ τ' : A} (g : τ ⟶ τ'),
    compHom comp (idHom id _) (F.map g) ◁ (γ τ').hom ≫
        ((leftUnitor _ _).hom.naturality (F.map g)).hom =
      (pasteNat (compNat comp (ι.naturality g) (idNat (F.map g))) (χ.naturality g)).hom ≫
        (γ τ).hom ▷ F.map g

/-- The cells `δ` at an arrow. -/
abbrev RightCellAt (τ : A) :=
  compHom comp (𝟙 (F.obj τ)) (ι'.app τ) ≫ χ'.app τ ≅ rApp rightUnitor (F.obj τ)

/-- Naturality of the cells `δ`. -/
def RightNaturalAt (δ : ∀ τ, RightCellAt rightUnitor χ' ι' τ) : Prop :=
  ∀ {τ τ' : A} (g : τ ⟶ τ'),
    compHom comp (F.map g) (idHom id _) ◁ (δ τ').hom ≫
        ((rightUnitor _ _).hom.naturality (F.map g)).hom =
      (pasteNat (compNat comp (idNat (F.map g)) (ι'.naturality g)) (χ'.naturality g)).hom ≫
        (δ τ).hom ▷ F.map g

variable {χ ι χ' ι'}

/-- The restriction of the cells `γ`. -/
theorem exists_pullLeft {F₁ : B ⥤ᵖ Arrow D a b} {E₁ : B ⥤ᵖ Arrow D a a} (hF : F₁ = R.comp F)
    (hE : E₁ = R.comp E) {χ₁ : tensorOf comp E₁ F₁ ⟶ F₁} {ι₁ : identityOf id B a ⟶ E₁}
    (hχ : χ.preWhisker R ≍ χ₁) (hι : ι.preWhisker R ≍ ι₁) {γ : ∀ τ, LeftCellAt leftUnitor χ ι τ}
    (hγ : LeftNaturalAt leftUnitor χ ι γ) :
    ∃ γ₁ : ∀ τ, LeftCellAt leftUnitor χ₁ ι₁ τ,
      LeftNaturalAt leftUnitor χ₁ ι₁ γ₁ ∧ ∀ τ, γ (R.obj τ) ≍ γ₁ τ := by
  subst hF hE
  obtain rfl := eq_of_heq ((preWhisker_heq_pullComposite R χ).symm.trans hχ)
  obtain rfl := eq_of_heq ((preWhisker_heq_pullIdentity R ι).symm.trans hι)
  exact ⟨fun τ => γ (R.obj τ), fun g => hγ (R.map g), fun _ => .rfl⟩

/-- The restriction of the cells `δ`. -/
theorem exists_pullRight {F₁ : B ⥤ᵖ Arrow D a b} {E₁ : B ⥤ᵖ Arrow D b b} (hF : F₁ = R.comp F)
    (hE : E₁ = R.comp E') {χ₁ : tensorOf comp F₁ E₁ ⟶ F₁} {ι₁ : identityOf id B b ⟶ E₁}
    (hχ : χ'.preWhisker R ≍ χ₁) (hι : ι'.preWhisker R ≍ ι₁)
    {δ : ∀ τ, RightCellAt rightUnitor χ' ι' τ} (hδ : RightNaturalAt rightUnitor χ' ι' δ) :
    ∃ δ₁ : ∀ τ, RightCellAt rightUnitor χ₁ ι₁ τ,
      RightNaturalAt rightUnitor χ₁ ι₁ δ₁ ∧ ∀ τ, δ (R.obj τ) ≍ δ₁ τ := by
  subst hF hE
  obtain rfl := eq_of_heq ((preWhisker_heq_pullComposite R χ').symm.trans hχ)
  obtain rfl := eq_of_heq ((preWhisker_heq_pullIdentity R ι').symm.trans hι)
  exact ⟨fun τ => δ (R.obj τ), fun g => hδ (R.map g), fun _ => .rfl⟩

end Units

end Cells

variable (χ : Composites comp) (ι : Units id) (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)}

/-- The cells `ω` of a string. -/
abbrev AssocCellOf (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (τ : D.obj (op s)) :=
  AssocCellAt associator (χ s ij jk) (χ s (ij.trans jk) kl) (χ s jk kl) (χ s ij (jk.trans kl)) τ

/-- Naturality of the cells `ω`. -/
abbrev AssocNatural (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (ω : ∀ τ : D.obj (op s), AssocCellOf associator χ s ij jk kl τ) : Prop :=
  AssocNaturalAt associator (χ s ij jk) (χ s (ij.trans jk) kl) (χ s jk kl) (χ s ij (jk.trans kl)) ω

/-- The cells `γ` of a string. -/
abbrev LeftCellOf (ij : i ≤ j) (τ : D.obj (op s)) :=
  LeftCellAt leftUnitor (χ s le_rfl ij) (ι s i) τ

/-- Naturality of the cells `γ`. -/
abbrev LeftNatural (ij : i ≤ j)
    (γ : ∀ τ : D.obj (op s), LeftCellOf leftUnitor χ ι s ij τ) : Prop :=
  LeftNaturalAt leftUnitor (χ s le_rfl ij) (ι s i) γ

/-- The cells `δ` of a string. -/
abbrev RightCellOf (ij : i ≤ j) (τ : D.obj (op s)) :=
  RightCellAt rightUnitor (χ s ij le_rfl) (ι s j) τ

/-- Naturality of the cells `δ`. -/
abbrev RightNatural (ij : i ≤ j)
    (δ : ∀ τ : D.obj (op s), RightCellOf rightUnitor χ ι s ij τ) : Prop :=
  RightNaturalAt rightUnitor (χ s ij le_rfl) (ι s j) δ

variable {χ ι} (hχ : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k),
    (χ ⟨m, s.vert ∘ θ⟩ ij jk).preWhisker (restrict D s θ) ≍ χ s (θ.monotone ij) (θ.monotone jk))
  (hι : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) (i : Fin (m + 1)),
    (ι ⟨m, s.vert ∘ θ⟩ i).preWhisker (restrict D s θ) ≍ ι s (θ i))

section Maps

variable {s} {t : LabelledSimplex O} (f : t ⟶ s)

include hχ in
/-- The comparisons of composites agree with their restrictions along all maps of simplices. -/
theorem composites_map {i j k : Fin (t.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    (χ t ij jk).preWhisker (D.map f.op) ≍
      χ s (f.1.toOrderHom.monotone ij) (f.1.toOrderHom.monotone jk) := by
  obtain ⟨m, v⟩ := t
  obtain ⟨θ, hθ⟩ : {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋s.len⦌ //
    ∀ i, s.vert (θ.toOrderHom i) = v i} := f
  obtain rfl : s.vert ∘ θ.toOrderHom = v := funext hθ
  exact hχ s θ.toOrderHom ij jk

include hι in
/-- The comparisons of identities agree with their restrictions along all maps of simplices. -/
theorem units_map (i : Fin (t.len + 1)) : (ι t i).preWhisker (D.map f.op) ≍ ι s (pos f i) := by
  obtain ⟨m, v⟩ := t
  obtain ⟨θ, hθ⟩ : {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋s.len⦌ //
    ∀ i, s.vert (θ.toOrderHom i) = v i} := f
  obtain rfl : s.vert ∘ θ.toOrderHom = v := funext hθ
  exact hι s θ.toOrderHom i

end Maps

include hχ in
/-- Modifications `ω` on the tetrahedra extend to all simplices. -/
theorem exists_assocCells
    (ω₀ : ∀ a b c d τ, AssocCellOf associator χ (quadruple a b c d) (i := 0) (j := 1) (k := 2)
      (l := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) τ)
    (h₀ : ∀ a b c d, AssocNatural associator χ (quadruple a b c d) _ _ _ (ω₀ a b c d)) :
    ∃ ω : ∀ (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
        (kl : k ≤ l) (τ : D.obj (op s)), AssocCellOf associator χ s ij jk kl τ,
      (∀ (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
        (kl : k ≤ l), AssocNatural associator χ s ij jk kl (ω s ij jk kl)) ∧
      ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
        {i j k l : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (τ : D.obj (op s)),
        ω ⟨m, s.vert ∘ θ⟩ ij jk kl ((restrict D s θ).obj τ) ≍
          ω s (θ.monotone ij) (θ.monotone jk) (θ.monotone kl) τ := by
  have h (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (kl : k ≤ l) :=
    exists_pullAssoc associator (R := D.map (face₄ s ij jk kl).op)
      (F'₀₁ := arrow D s i j ij) (F'₁₂ := arrow D s j k jk) (F'₂₃ := arrow D s k l kl)
      (F'₀₂ := arrow D s i k (ij.trans jk)) (F'₁₃ := arrow D s j l (jk.trans kl))
      (F'₀₃ := arrow D s i l (ij.trans (jk.trans kl)))
      (arrow_eq_comp (face₄ s ij jk kl) (i := 0) (j := 1) _ rfl rfl)
      (arrow_eq_comp (face₄ s ij jk kl) (i := 1) (j := 2) _ rfl rfl)
      (arrow_eq_comp (face₄ s ij jk kl) (i := 2) (j := 3) _ rfl rfl)
      (arrow_eq_comp (face₄ s ij jk kl) (i := 0) (j := 2) _ rfl rfl)
      (arrow_eq_comp (face₄ s ij jk kl) (i := 1) (j := 3) _ rfl rfl)
      (arrow_eq_comp (face₄ s ij jk kl) (i := 0) (j := 3) _ rfl rfl)
      (composites_map hχ (face₄ s ij jk kl) _ _) (composites_map hχ (face₄ s ij jk kl) _ _)
      (composites_map hχ (face₄ s ij jk kl) _ _) (composites_map hχ (face₄ s ij jk kl) _ _)
      (h₀ (s.vert i) (s.vert j) (s.vert k) (s.vert l))
  choose ω h₁ h₂ using @h
  refine ⟨ω, h₁, fun s m θ i j k l ij jk kl τ => (h₂ _ ij jk kl _).symm.trans (.trans ?_
    (h₂ s (θ.monotone ij) (θ.monotone jk) (θ.monotone kl) τ))⟩
  refine congr_arg_heq
    (fun σ => ω₀ (s.vert (θ i)) (s.vert (θ j)) (s.vert (θ k)) (s.vert (θ l)) σ) ?_
  exact congrArg (fun R : D.obj (op s) ⥤ᵖ _ => R.obj τ)
    (restrict_comp_map θ (face₄ ⟨m, s.vert ∘ θ⟩ ij jk kl)
      (face₄ s (θ.monotone ij) (θ.monotone jk) (θ.monotone kl)) fun x => match x with
        | 0 | 1 | 2 | 3 => rfl)

include hχ hι in
/-- Modifications `γ` on the edges extend to all simplices. -/
theorem exists_leftCells
    (γ₀ : ∀ a b τ, LeftCellOf leftUnitor χ ι (pair a b) (i := 0) (j := 1)
      (of_decide_eq_true rfl) τ)
    (h₀ : ∀ a b, LeftNatural leftUnitor χ ι (pair a b) _ (γ₀ a b)) :
    ∃ γ : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
        LeftCellOf leftUnitor χ ι s ij τ,
      (∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j),
        LeftNatural leftUnitor χ ι s ij (γ s ij)) ∧
      ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
        {i j : Fin (m + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
        γ ⟨m, s.vert ∘ θ⟩ ij ((restrict D s θ).obj τ) ≍ γ s (θ.monotone ij) τ := by
  have h (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
      ∃ γ : ∀ τ, LeftCellOf leftUnitor χ ι s ij τ, LeftNatural leftUnitor χ ι s ij γ ∧
        ∀ τ, γ₀ _ _ ((D.map (s.edge i j ij).op : D.obj (op s) ⥤ᵖ _).obj τ) ≍ γ τ := by
    have hF : arrow D s i j ij =
        (D.map (s.edge i j ij).op).comp (arrow D (pair (s.vert i) (s.vert j)) 0 1) :=
      arrow_eq_comp (s.edge i j ij) (i := 0) (j := 1) _ rfl rfl
    have hE : arrow D s i i le_rfl =
        (D.map (s.edge i j ij).op).comp (arrow D (pair (s.vert i) (s.vert j)) 0 0) :=
      arrow_eq_comp (s.edge i j ij) (i := 0) (j := 0) _ rfl rfl
    have hχ' : (χ (pair (s.vert i) (s.vert j)) (i := 0) (j := 0) (k := 1) (le_refl 0)
        (of_decide_eq_true rfl)).preWhisker (D.map (s.edge i j ij).op) ≍ χ s (le_refl i) ij :=
      composites_map hχ (s.edge i j ij) _ _
    have hι' : (ι (pair (s.vert i) (s.vert j)) 0).preWhisker (D.map (s.edge i j ij).op) ≍ ι s i :=
      units_map hι (s.edge i j ij) 0
    exact exists_pullLeft leftUnitor hF hE hχ' hι' (h₀ (s.vert i) (s.vert j))
  choose γ h₁ h₂ using @h
  refine ⟨γ, h₁, fun s m θ i j ij τ => (h₂ _ ij _).symm.trans (.trans ?_
    (h₂ s (θ.monotone ij) τ))⟩
  refine congr_arg_heq (fun σ => γ₀ (s.vert (θ i)) (s.vert (θ j)) σ) ?_
  exact congrArg (fun R : D.obj (op s) ⥤ᵖ _ => R.obj τ)
    (restrict_comp_map θ (edge ⟨m, s.vert ∘ θ⟩ i j ij) (s.edge (θ i) (θ j) (θ.monotone ij))
      fun x => match x with
        | 0 | 1 => rfl)

include hχ hι in
/-- Modifications `δ` on the edges extend to all simplices. -/
theorem exists_rightCells
    (δ₀ : ∀ a b τ, RightCellOf rightUnitor χ ι (pair a b) (i := 0) (j := 1)
      (of_decide_eq_true rfl) τ)
    (h₀ : ∀ a b, RightNatural rightUnitor χ ι (pair a b) _ (δ₀ a b)) :
    ∃ δ : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
        RightCellOf rightUnitor χ ι s ij τ,
      (∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j),
        RightNatural rightUnitor χ ι s ij (δ s ij)) ∧
      ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
        {i j : Fin (m + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
        δ ⟨m, s.vert ∘ θ⟩ ij ((restrict D s θ).obj τ) ≍ δ s (θ.monotone ij) τ := by
  have h (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
      ∃ δ : ∀ τ, RightCellOf rightUnitor χ ι s ij τ, RightNatural rightUnitor χ ι s ij δ ∧
        ∀ τ, δ₀ _ _ ((D.map (s.edge i j ij).op : D.obj (op s) ⥤ᵖ _).obj τ) ≍ δ τ := by
    have hF : arrow D s i j ij =
        (D.map (s.edge i j ij).op).comp (arrow D (pair (s.vert i) (s.vert j)) 0 1) :=
      arrow_eq_comp (s.edge i j ij) (i := 0) (j := 1) _ rfl rfl
    have hE : arrow D s j j le_rfl =
        (D.map (s.edge i j ij).op).comp (arrow D (pair (s.vert i) (s.vert j)) 1 1) :=
      arrow_eq_comp (s.edge i j ij) (i := 1) (j := 1) _ rfl rfl
    have hχ' : (χ (pair (s.vert i) (s.vert j)) (i := 0) (j := 1) (k := 1)
        (of_decide_eq_true rfl) (le_refl 1)).preWhisker (D.map (s.edge i j ij).op) ≍
          χ s ij (le_refl j) :=
      composites_map hχ (s.edge i j ij) _ _
    have hι' : (ι (pair (s.vert i) (s.vert j)) 1).preWhisker (D.map (s.edge i j ij).op) ≍ ι s j :=
      units_map hι (s.edge i j ij) 1
    exact exists_pullRight rightUnitor hF hE hχ' hι' (h₀ (s.vert i) (s.vert j))
  choose δ h₁ h₂ using @h
  refine ⟨δ, h₁, fun s m θ i j ij τ => (h₂ _ ij _).symm.trans (.trans ?_
    (h₂ s (θ.monotone ij) τ))⟩
  refine congr_arg_heq (fun σ => δ₀ (s.vert (θ i)) (s.vert (θ j)) σ) ?_
  exact congrArg (fun R : D.obj (op s) ⥤ᵖ _ => R.obj τ)
    (restrict_comp_map θ (edge ⟨m, s.vert ∘ θ⟩ i j ij) (s.edge (θ i) (θ j) (θ.monotone ij))
      fun x => match x with
        | 0 | 1 => rfl)

end StatementNotions.SegalTricategory
