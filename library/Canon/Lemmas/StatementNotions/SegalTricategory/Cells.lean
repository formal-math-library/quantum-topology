/-
The strings of a Segal diagram as strings of arrows in a tricategory.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.Extension
import Canon.Lemmas.StatementNotions.SegalTricategory.StringMaps

/-!
# The strings of a Segal diagram as strings of arrows in a tricategory

The arrows of a Segal diagram are those of a tricategory. Its composition, its identities and its
constraints are chosen together with comparisons of all the strings of the diagram with them. So
each string of the diagram is a string of arrows in the tricategory.

* `StatementNotions.SegalTricategory.TricategoryData`: the data, except for the modifications.
* `StatementNotions.SegalTricategory.TricategoryData.string`: the strings of arrows.
* `StatementNotions.SegalTricategory.TricategoryData.map`: their maps.
-/

universe w v u uO

noncomputable section

open CategoryTheory Opposite CobordismLurie LabelledSimplex AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

open Trifunctor

variable {O : Type uO} (D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u})

/-- Equal transformations have equal components. -/
theorem app_heq {A B : Bicat.{w, v, u}} {P P' Q Q' : A ⥤ᵖ B} (hP : P = P') (hQ : Q = Q')
    {σ : P ⟶ Q} {σ' : P' ⟶ Q'} (h : σ ≍ σ') (τ : A) : σ.app τ ≍ σ'.app τ := by
  subst hP hQ
  rw [eq_of_heq h]

/-- The arrows of a face are arrows of the string. -/
theorem arrow_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) :
    (restrict D s θ).comp (arrow D ⟨m, s.vert ∘ θ⟩ i j ij) =
      arrow D s (θ i) (θ j) (θ.monotone ij) :=
  restrict_comp_map θ (edge ⟨m, s.vert ∘ θ⟩ i j ij) (s.edge (θ i) (θ j) (θ.monotone ij))
    fun x => match x with
      | 0 | 1 => rfl

/-- The data of the tricategory of a Segal diagram, except for its modifications, with the
comparisons of the diagram with it. -/
structure TricategoryData where
  /-- The composition. -/
  comp : ∀ a b c : O, Arrow D a b × Arrow D b c ⥤ᵖ Arrow D a c
  /-- The identities. -/
  id : ∀ a : O, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Arrow D a a
  /-- The associator. -/
  associator : ∀ a b c d : O,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d)
  /-- The left unitor. -/
  leftUnitor : ∀ a b : O,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Arrow D a b))
  /-- The right unitor. -/
  rightUnitor : ∀ a b : O,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Arrow D a b))
  /-- The comparisons of composites. -/
  χ : Composites comp
  isEquivalence_χ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    (τ : D.obj (op s)) : Bicategory.IsEquivalence ((χ s ij jk).app τ)
  χ_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    (χ ⟨m, s.vert ∘ θ⟩ ij jk).preWhisker (restrict D s θ) ≍ χ s (θ.monotone ij) (θ.monotone jk)
  /-- The comparisons of identities. -/
  ι : Units id
  isEquivalence_ι (s : LabelledSimplex O) (i : Fin (s.len + 1)) (τ : D.obj (op s)) :
    Bicategory.IsEquivalence ((ι s i).app τ)
  ι_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    (i : Fin (m + 1)) : (ι ⟨m, s.vert ∘ θ⟩ i).preWhisker (restrict D s θ) ≍ ι s (θ i)
  /-- The comparisons with the associator. -/
  ω (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (τ : D.obj (op s)) : AssocCellOf associator χ s ij jk kl τ
  ω_naturality (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    (kl : k ≤ l) : AssocNatural associator χ s ij jk kl (ω s ij jk kl)
  ω_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k l : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (τ : D.obj (op s)) :
    ω ⟨m, s.vert ∘ θ⟩ ij jk kl ((restrict D s θ).obj τ) ≍
      ω s (θ.monotone ij) (θ.monotone jk) (θ.monotone kl) τ
  /-- The comparisons with the left unitor. -/
  γ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    LeftCellOf leftUnitor χ ι s ij τ
  γ_naturality (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
    LeftNatural leftUnitor χ ι s ij (γ s ij)
  γ_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    γ ⟨m, s.vert ∘ θ⟩ ij ((restrict D s θ).obj τ) ≍ γ s (θ.monotone ij) τ
  /-- The comparisons with the right unitor. -/
  δ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    RightCellOf rightUnitor χ ι s ij τ
  δ_naturality (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
    RightNatural rightUnitor χ ι s ij (δ s ij)
  δ_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    δ ⟨m, s.vert ∘ θ⟩ ij ((restrict D s θ).obj τ) ≍ δ s (θ.monotone ij) τ

namespace TricategoryData

variable {D} (T : TricategoryData D)

/-- The string of arrows of a string of the diagram. -/
def string (s : LabelledSimplex O) (τ : D.obj (op s)) :
    ArrowString T.associator T.leftUnitor T.rightUnitor s.vert where
  arr i j ij := (arrow D s i j ij).obj τ
  χ ij jk := (T.χ s ij jk).app τ
  isEquivalence_χ ij jk := T.isEquivalence_χ s ij jk τ
  ι i := (T.ι s i).app τ
  isEquivalence_ι i := T.isEquivalence_ι s i τ
  ω ij jk kl := T.ω s ij jk kl τ
  γ ij := T.γ s ij τ
  δ ij := T.δ s ij τ

/-- The strings of a face. -/
theorem string_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    (τ : D.obj (op s)) :
    T.string ⟨m, s.vert ∘ θ⟩ ((restrict D s θ).obj τ) = (T.string s τ).comap θ := by
  have harr {i j : Fin (m + 1)} (ij : i ≤ j) := arrow_restrict D s θ ij
  exact ArrowString.ext_heq (fun i j ij => congrArg (fun R => R.obj τ) (harr ij))
    (fun ij jk => app_heq ((comp_tensorOf T.comp (restrict D s θ) _ _).trans
      (congrArg₂ (tensorOf T.comp) (harr ij) (harr jk))) (harr _) (T.χ_restrict s θ ij jk) τ)
    (fun i => app_heq (comp_identityOf T.id _) (harr _) (T.ι_restrict s θ i) τ)
    (fun ij jk kl => T.ω_restrict s θ ij jk kl τ) (fun ij => T.γ_restrict s θ ij τ)
    fun ij => T.δ_restrict s θ ij τ

/-- The map of strings of a map of the diagram. -/
def map {s : LabelledSimplex O} {τ τ' : D.obj (op s)} (g : τ ⟶ τ') :
    (T.string s τ).Map (T.string s τ') where
  app {i j} ij := (arrow D s i j ij).map g
  χ ij jk := (T.χ s ij jk).naturality g
  ι i := (T.ι s i).naturality g
  ω_comm ij jk kl := T.ω_naturality s ij jk kl g
  γ_comm ij := T.γ_naturality s ij g
  δ_comm ij := T.δ_naturality s ij g

end TricategoryData

end StatementNotions.SegalTricategory
