/-
The pentagon of the associators of the relative Deligne tensor product.
-/
import Canon.Lemmas.TensorCat.Dual.AssociatorIso
import Canon.Lemmas.TensorCat.Dual.QuadrupleBracketing
import Canon.Lemmas.TensorCat.InducedFunctor

/-!
# The pentagon of associators

For four composable bimodule categories both chains of associators from `((M ⊠ N) ⊠ K) ⊠ L` to
`M ⊠ (N ⊠ (K ⊠ L))` re-bracket the objects `((m ⊠ n) ⊠ x) ⊠ l`.

* `TensorCat.IsAssociatorIso.isQuadBracketingIso_comp`: the chain through
  `(M ⊠ N) ⊠ (K ⊠ L)`.
* `TensorCat.IsAssociatorIso.isQuadBracketingIso_whisker`: the chain through
  `(M ⊠ (N ⊠ K)) ⊠ L` and `M ⊠ ((N ⊠ K) ⊠ L)`.
* `TensorCat.FinBimodCat.Composite.IsAssociator.pentagon`: the two composites are isomorphic.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
variable {A B C D E : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction D L] [MonoidalRightAction E L] [BimoduleCategory D E L]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {W : Type u} [Category.{v} W] [Preadditive W] [Linear k W]
  [MonoidalLeftAction A W] [MonoidalRightAction E W] [BimoduleCategory A E W]
variable {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
  [MonoidalLeftAction C R] [MonoidalRightAction E R] [BimoduleCategory C E R]
variable {S : Type u} [Category.{v} S] [Preadditive S] [Linear k S]
  [MonoidalLeftAction B S] [MonoidalRightAction E S] [BimoduleCategory B E S]
variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]
  [MonoidalLeftAction A Z] [MonoidalRightAction E Z] [BimoduleCategory A E Z]

variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bW : BalancedFunctor k D X L W}
  [∀ l : L, Functor.LeftLinear (bW.functor.flip.obj l) A]
  [∀ ξ : X, Functor.RightLinear (bW.functor.obj ξ) E]
  {bR : BalancedFunctor k D K L R}
  [∀ l : L, Functor.LeftLinear (bR.functor.flip.obj l) C]
  [∀ x : K, Functor.RightLinear (bR.functor.obj x) E]
  {bS : BalancedFunctor k C N R S}
  [∀ r : R, Functor.LeftLinear (bS.functor.flip.obj r) B]
  [∀ n : N, Functor.RightLinear (bS.functor.obj n) E]
  {bZ : BalancedFunctor k B M S Z}
  [∀ s : S, Functor.LeftLinear (bZ.functor.flip.obj s) A]
  [∀ m : M, Functor.RightLinear (bZ.functor.obj m) E]

section Straight

variable {O : Type u} [Category.{v} O] [Preadditive O] [Linear k O]
  [MonoidalLeftAction A O] [MonoidalRightAction E O] [BimoduleCategory A E O]
  {bO : BalancedFunctor k C P R O}
  [∀ r : R, Functor.LeftLinear (bO.functor.flip.obj r) A]
  [∀ p : P, Functor.RightLinear (bO.functor.obj p) E]

omit [BimoduleCategory A B M] [BimoduleCategory B C N] [BimoduleCategory C D K]
  [BimoduleCategory D E L] [BimoduleCategory A C P] [BimoduleCategory A D X]
  [BimoduleCategory C E R] [BimoduleCategory B E S] in
/-- The associator of `M ⊠ N`, `K`, `L` followed by that of `M`, `N`, `K ⊠ L` re-brackets the
objects `((m ⊠ n) ⊠ x) ⊠ l`. -/
theorem IsAssociatorIso.isQuadBracketingIso_comp {a₁ : BimoduleFunctor k A E W O}
    {e₁ : ∀ (p : P) (x : K) (l : L),
      a₁.toFunctor.obj ((bW.functor.obj ((bX.functor.obj p).obj x)).obj l) ≅
        (bO.functor.obj p).obj ((bR.functor.obj x).obj l)}
    (h₁ : IsAssociatorIso bX bW bR bO a₁ e₁) {a₂ : BimoduleFunctor k A E O Z}
    {e₂ : ∀ (m : M) (n : N) (r : R),
      a₂.toFunctor.obj ((bO.functor.obj ((bP.functor.obj m).obj n)).obj r) ≅
        (bZ.functor.obj m).obj ((bS.functor.obj n).obj r)}
    (h₂ : IsAssociatorIso bP bO bS bZ a₂ e₂) :
    IsQuadBracketingIso bP bX bW bR bS bZ (a₁.comp a₂)
      (fun m n x l => a₂.toFunctor.mapIso (e₁ ((bP.functor.obj m).obj n) x l) ≪≫
        e₂ m n ((bR.functor.obj x).obj l)) := by
  obtain ⟨nat₁, B₁, C₁, l₁, r₁⟩ := h₁
  obtain ⟨nat₂, B₂, C₂, l₂, r₂⟩ := h₂
  have p₁ : ∀ {p p' : P} (f : p ⟶ p') (x : K) (l : L),
      a₁.toFunctor.map ((bW.functor.map ((bX.functor.map f).app x)).app l) ≫ (e₁ p' x l).hom =
        (e₁ p x l).hom ≫ (bO.functor.map f).app ((bR.functor.obj x).obj l) :=
    fun f x l => by simpa using nat₁ f (𝟙 x) (𝟙 l)
  have q₂ : ∀ (m : M) (n : N) {r r' : R} (u : r ⟶ r'),
      a₂.toFunctor.map ((bO.functor.obj ((bP.functor.obj m).obj n)).map u) ≫ (e₂ m n r').hom =
        (e₂ m n r).hom ≫ (bZ.functor.obj m).map ((bS.functor.obj n).map u) :=
    fun m n _ _ u => by simpa using nat₂ (𝟙 m) (𝟙 n) u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m m' n n' x x' l l' f g u j
    change a₂.toFunctor.map (a₁.toFunctor.map _) ≫
        a₂.toFunctor.map (e₁ ((bP.functor.obj m').obj n') x' l').hom ≫
          (e₂ m' n' ((bR.functor.obj x').obj l')).hom =
      (a₂.toFunctor.map (e₁ ((bP.functor.obj m).obj n) x l).hom ≫
          (e₂ m n ((bR.functor.obj x).obj l)).hom) ≫ _
    rw [← a₂.toFunctor.map_comp_assoc, nat₁, a₂.toFunctor.map_comp, Category.assoc,
      Category.assoc, nat₂]
  · intro m β n x l
    have h := B₂ m β n ((bR.functor.obj x).obj l)
    change a₂.toFunctor.map (a₁.toFunctor.map
          ((bW.functor.map ((bX.functor.map (bP.balancing m β n).hom).app x)).app l)) ≫
        (a₂.toFunctor.map (e₁ ((bP.functor.obj m).obj (β ⊙ₗ n)) x l).hom ≫
          (e₂ m (β ⊙ₗ n) ((bR.functor.obj x).obj l)).hom) ≫ _ =
      (a₂.toFunctor.map (e₁ ((bP.functor.obj (m ⊙ᵣ β)).obj n) x l).hom ≫
          (e₂ (m ⊙ᵣ β) n ((bR.functor.obj x).obj l)).hom) ≫ _
    rw [Category.assoc, ← a₂.toFunctor.map_comp_assoc, p₁, a₂.toFunctor.map_comp,
      Category.assoc, Category.assoc, h]
  · intro m n γ x l
    let p := (bP.functor.obj m).obj n
    have h := C₂ m n γ ((bR.functor.obj x).obj l)
    have hB := B₁ p γ x l
    change a₂.toFunctor.map (a₁.toFunctor.map
          ((bW.functor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing p γ x).hom)).app l)) ≫
        (a₂.toFunctor.map (e₁ p (γ ⊙ₗ x) l).hom ≫
          (e₂ m n ((bR.functor.obj (γ ⊙ₗ x)).obj l)).hom) ≫
          (bZ.functor.obj m).map ((bS.functor.obj n).map (δₗ (bR.functor.flip.obj l) γ x)) =
      (a₂.toFunctor.map (e₁ ((bP.functor.obj m).obj (n ⊙ᵣ γ)) x l).hom ≫
          (e₂ m (n ⊙ᵣ γ) ((bR.functor.obj x).obj l)).hom) ≫ _
    have q := q₂ m n (δₗ (bR.functor.flip.obj l) γ x)
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc] at h hB ⊢
    erw [← q]
    simp only [← a₂.toFunctor.map_comp_assoc]
    rw [hB, reassoc_of% p₁]
    simp only [a₂.toFunctor.map_comp, Category.assoc]
    exact congrArg _ h
  · intro m n x d l
    let p := (bP.functor.obj m).obj n
    change a₂.toFunctor.map (a₁.toFunctor.map
          ((bW.functor.map (δᵣ (bX.functor.obj p) x d)).app l ≫
            (bW.balancing ((bX.functor.obj p).obj x) d l).hom)) ≫
        a₂.toFunctor.map (e₁ p x (d ⊙ₗ l)).hom ≫
          (e₂ m n ((bR.functor.obj x).obj (d ⊙ₗ l))).hom =
      (a₂.toFunctor.map (e₁ p (x ⊙ᵣ d) l).hom ≫
          (e₂ m n ((bR.functor.obj (x ⊙ᵣ d)).obj l)).hom) ≫ _
    rw [← a₂.toFunctor.map_comp_assoc, C₁, a₂.toFunctor.map_comp, Category.assoc,
      Category.assoc, q₂]
  · intro α m n x l
    let p := (bP.functor.obj m).obj n
    let r := (bR.functor.obj x).obj l
    have h := l₂ α m n r
    have hl := l₁ α p x l
    change a₂.toFunctor.map (a₁.toFunctor.map ((bW.functor.map
            ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
              δₗ (bX.functor.flip.obj x) α p)).app l ≫
          δₗ (bW.functor.flip.obj l) α ((bX.functor.obj p).obj x))) ≫
        (a₂.toFunctor.map (δₗ a₁.toFunctor α ((bW.functor.obj ((bX.functor.obj p).obj x)).obj l)) ≫
          δₗ a₂.toFunctor α
            (a₁.toFunctor.obj ((bW.functor.obj ((bX.functor.obj p).obj x)).obj l))) ≫
          (α ⊴ₗ (a₂.toFunctor.map (e₁ p x l).hom ≫ (e₂ m n r).hom)) =
      (a₂.toFunctor.map (e₁ ((bP.functor.obj (α ⊙ₗ m)).obj n) x l).hom ≫
          (e₂ (α ⊙ₗ m) n r).hom) ≫ _
    have hp : a₁.toFunctor.map
          ((bW.functor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x)).app l) ≫
          (e₁ (α ⊙ₗ p) x l).hom =
        (e₁ ((bP.functor.obj (α ⊙ₗ m)).obj n) x l).hom ≫
          (bO.functor.map (δₗ (bP.functor.flip.obj n) α m)).app r :=
      p₁ _ x l
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp] at h hl ⊢
    rw [← δₗ_naturality_right_assoc]
    simp only [← a₂.toFunctor.map_comp_assoc]
    rw [hl, reassoc_of% hp]
    simp only [a₂.toFunctor.map_comp, Category.assoc]
    exact congrArg _ h
  · intro m n x l ε
    let p := (bP.functor.obj m).obj n
    let r := (bR.functor.obj x).obj l
    have h := r₂ m n r ε
    have hr := r₁ p x l ε
    change a₂.toFunctor.map (a₁.toFunctor.map
          (δᵣ (bW.functor.obj ((bX.functor.obj p).obj x)) l ε)) ≫
        (a₂.toFunctor.map (δᵣ a₁.toFunctor ((bW.functor.obj ((bX.functor.obj p).obj x)).obj l) ε) ≫
          δᵣ a₂.toFunctor
            (a₁.toFunctor.obj ((bW.functor.obj ((bX.functor.obj p).obj x)).obj l)) ε) ≫
          ((a₂.toFunctor.map (e₁ p x l).hom ≫ (e₂ m n r).hom) ⊵ᵣ ε) =
      (a₂.toFunctor.map (e₁ p x (l ⊙ᵣ ε)).hom ≫
          (e₂ m n ((bR.functor.obj x).obj (l ⊙ᵣ ε))).hom) ≫ _
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [← δᵣ_naturality_left_assoc]
    simp only [← a₂.toFunctor.map_comp_assoc]
    rw [hr]
    simp only [a₂.toFunctor.map_comp, Category.assoc]
    rw [h, reassoc_of% q₂]

end Straight

section Whisker

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]
variable {U : Type u} [Category.{v} U] [Preadditive U] [Linear k U]
  [MonoidalLeftAction B U] [MonoidalRightAction E U] [BimoduleCategory B E U]
variable {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
  [MonoidalLeftAction A V] [MonoidalRightAction E V] [BimoduleCategory A E V]
variable {T : Type u} [Category.{v} T] [Preadditive T] [Linear k T]
  [MonoidalLeftAction A T] [MonoidalRightAction E T] [BimoduleCategory A E T]
variable {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
  {bU : BalancedFunctor k D Q L U}
  [∀ l : L, Functor.LeftLinear (bU.functor.flip.obj l) B]
  [∀ q : Q, Functor.RightLinear (bU.functor.obj q) E]
  {bV : BalancedFunctor k D Y L V}
  [∀ l : L, Functor.LeftLinear (bV.functor.flip.obj l) A]
  [∀ y : Y, Functor.RightLinear (bV.functor.obj y) E]
  {bT : BalancedFunctor k B M U T}
  [∀ z : U, Functor.LeftLinear (bT.functor.flip.obj z) A]
  [∀ m : M, Functor.RightLinear (bT.functor.obj m) E]

omit [BimoduleCategory B C N] [BimoduleCategory C D K] [BimoduleCategory A C P]
  [BimoduleCategory C E R] [BimoduleCategory B D Q] in
/-- The associator of `M`, `N`, `K` times `L`, then that of `M`, `N ⊠ K`, `L`, then `M` times
the associator of `N`, `K`, `L` re-brackets the objects `((m ⊠ n) ⊠ x) ⊠ l`. -/
theorem IsAssociatorIso.isQuadBracketingIso_whisker (hV : bV.IsBimoduleBalanced A E)
    (hZ : bZ.IsBimoduleBalanced A E) {a₁ : BimoduleFunctor k A D X Y}
    {e₁ : ∀ (m : M) (n : N) (x : K),
      a₁.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
    (h₁ : IsAssociatorIso bP bX bQ bY a₁ e₁) {f₁ : BimoduleFunctor k A E W V}
    {η : ∀ (ξ : X) (l : L), f₁.toFunctor.obj ((bW.functor.obj ξ).obj l) ≅
      (bV.functor.obj (a₁.toFunctor.obj ξ)).obj l}
    (hη : IsInducedFunctorIso bW bV a₁ (BimoduleFunctor.id k D E L) f₁ η)
    {a₂ : BimoduleFunctor k A E V T}
    {e₂ : ∀ (m : M) (q : Q) (l : L),
      a₂.toFunctor.obj ((bV.functor.obj ((bY.functor.obj m).obj q)).obj l) ≅
        (bT.functor.obj m).obj ((bU.functor.obj q).obj l)}
    (h₂ : IsAssociatorIso bY bV bU bT a₂ e₂) {a₃ : BimoduleFunctor k B E U S}
    {e₃ : ∀ (n : N) (x : K) (l : L),
      a₃.toFunctor.obj ((bU.functor.obj ((bQ.functor.obj n).obj x)).obj l) ≅
        (bS.functor.obj n).obj ((bR.functor.obj x).obj l)}
    (h₃ : IsAssociatorIso bQ bU bR bS a₃ e₃) {f₃ : BimoduleFunctor k A E T Z}
    {ρ : ∀ (m : M) (z : U), f₃.toFunctor.obj ((bT.functor.obj m).obj z) ≅
      (bZ.functor.obj m).obj (a₃.toFunctor.obj z)}
    (hρ : IsInducedFunctorIso bT bZ (BimoduleFunctor.id k A B M) a₃ f₃ ρ) :
    IsQuadBracketingIso bP bX bW bR bS bZ (f₁.comp (a₂.comp f₃))
      (fun m n x l => (a₂.comp f₃).toFunctor.mapIso
          (η ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) l ≪≫
            (bV.functor.mapIso (e₁ m n x)).app l) ≪≫
        (f₃.toFunctor.mapIso (e₂ m ((bQ.functor.obj n).obj x) l) ≪≫
          ρ m ((bU.functor.obj ((bQ.functor.obj n).obj x)).obj l)) ≪≫
        (bZ.functor.obj m).mapIso (e₃ n x l)) := by
  obtain ⟨nat₁, B₁, C₁, l₁, r₁⟩ := h₁
  obtain ⟨nat₂, B₂, C₂, l₂, r₂⟩ := h₂
  obtain ⟨nat₃, B₃, C₃, l₃, r₃⟩ := h₃
  obtain ⟨ηnat, ηB, ηl, ηr⟩ := hη
  obtain ⟨ρnat, ρB, ρl, ρr⟩ := hρ
  -- the comparisons `f₁ (((m ⊠ n) ⊠ x) ⊠ l) ≅ (m ⊠ (n ⊠ x)) ⊠ l`
  let c : ∀ (m : M) (n : N) (x : K) (l : L),
      f₁.toFunctor.obj
          ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ≅
        (bV.functor.obj ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x))).obj l :=
    fun m n x l => η ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) l ≪≫
      (bV.functor.mapIso (e₁ m n x)).app l
  have η₁ : ∀ {ξ ξ' : X} (f : ξ ⟶ ξ') (l : L),
      f₁.toFunctor.map ((bW.functor.map f).app l) ≫ (η ξ' l).hom =
        (η ξ l).hom ≫ (bV.functor.map (a₁.toFunctor.map f)).app l :=
    fun f l => by simpa using ηnat f (𝟙 l)
  have η₂ : ∀ (ξ : X) {l l' : L} (j : l ⟶ l'),
      f₁.toFunctor.map ((bW.functor.obj ξ).map j) ≫ (η ξ l').hom =
        (η ξ l).hom ≫ (bV.functor.obj (a₁.toFunctor.obj ξ)).map j :=
    fun ξ _ _ j => by simpa using ηnat (𝟙 ξ) j
  have ηB' : ∀ (ξ : X) (d : D) (l : L),
      f₁.toFunctor.map (bW.balancing ξ d l).hom ≫ (η ξ (d ⊙ₗ l)).hom =
        (η (ξ ⊙ᵣ d) l).hom ≫ (bV.functor.map (δᵣ a₁.toFunctor ξ d)).app l ≫
          (bV.balancing (a₁.toFunctor.obj ξ) d l).hom :=
    fun ξ d l => by simpa using ηB ξ d l
  have ηr' : ∀ (ξ : X) (l : L) (ε : E),
      f₁.toFunctor.map (δᵣ (bW.functor.obj ξ) l ε) ≫
          δᵣ f₁.toFunctor ((bW.functor.obj ξ).obj l) ε ≫ ((η ξ l).hom ⊵ᵣ ε) =
        (η ξ (l ⊙ᵣ ε)).hom ≫ δᵣ (bV.functor.obj (a₁.toFunctor.obj ξ)) l ε :=
    fun ξ l ε => by simpa using ηr ξ l ε
  have c_nat : ∀ {m m' : M} {n n' : N} {x x' : K} {l l' : L} (f : m ⟶ m') (g : n ⟶ n')
      (u : x ⟶ x') (j : l ⟶ l'),
      f₁.toFunctor.map ((bW.functor.map ((bX.functor.map ((bP.functor.map f).app n ≫
              (bP.functor.obj m').map g)).app x ≫
            (bX.functor.obj ((bP.functor.obj m').obj n')).map u)).app l ≫
          (bW.functor.obj ((bX.functor.obj ((bP.functor.obj m').obj n')).obj x')).map j) ≫
          (c m' n' x' l').hom =
        (c m n x l).hom ≫
          (bV.functor.map ((bY.functor.map f).app ((bQ.functor.obj n).obj x) ≫
            (bY.functor.obj m').map ((bQ.functor.map g).app x ≫
              (bQ.functor.obj n').map u))).app l ≫
          (bV.functor.obj ((bY.functor.obj m').obj ((bQ.functor.obj n').obj x'))).map j := by
    intro m m' n n' x x' l l' f g u j
    simp only [c, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
    rw [f₁.toFunctor.map_comp, Category.assoc, reassoc_of% η₂, reassoc_of% η₁,
      (bV.functor.map (e₁ m' n' x').hom).naturality, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, nat₁, Functor.map_comp, NatTrans.comp_app, Category.assoc,
      Category.assoc]
  have cB : ∀ (m : M) (β : B) (n : N) (x : K) (l : L),
      f₁.toFunctor.map
            ((bW.functor.map ((bX.functor.map (bP.balancing m β n).hom).app x)).app l) ≫
          (c m (β ⊙ₗ n) x l).hom ≫
            (bV.functor.map ((bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n))).app l =
        (c (m ⊙ᵣ β) n x l).hom ≫
          (bV.functor.map (bY.balancing m β ((bQ.functor.obj n).obj x)).hom).app l := by
    intro m β n x l
    simp only [c, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% η₁]
    congr 1
    simp only [← NatTrans.comp_app, ← Functor.map_comp, B₁ m β n x]
  have cC : ∀ (m : M) (n : N) (γ : C) (x : K) (l : L),
      f₁.toFunctor.map ((bW.functor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom)).app l) ≫
          (c m n (γ ⊙ₗ x) l).hom =
        (c m (n ⊙ᵣ γ) x l).hom ≫
          (bV.functor.map ((bY.functor.obj m).map (bQ.balancing n γ x).hom)).app l := by
    intro m n γ x l
    simp only [c, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% η₁, ← NatTrans.comp_app, ← Functor.map_comp, C₁, Functor.map_comp,
      NatTrans.comp_app]
  have cD : ∀ (m : M) (n : N) (x : K) (d : D) (l : L),
      f₁.toFunctor.map
            ((bW.functor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)).app l ≫
              (bW.balancing ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d l).hom) ≫
          (c m n x (d ⊙ₗ l)).hom =
        (c m n (x ⊙ᵣ d) l).hom ≫
          (bV.functor.map ((bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d))).app l ≫
          (bV.functor.map (δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d)).app l ≫
            (bV.balancing ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x)) d l).hom := by
    intro m n x d l
    have hb : (bV.functor.map ((e₁ m n x).hom ⊵ᵣ d)).app l ≫
          (bV.balancing ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x)) d l).hom =
        (bV.balancing (a₁.toFunctor.obj
            ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) d l).hom ≫
          (bV.functor.map (e₁ m n x).hom).app (d ⊙ₗ l) := by
      simpa using bV.balancing_naturality (e₁ m n x).hom (𝟙 d) (𝟙 l)
    have hr := congrArg (fun t => (bV.functor.map t).app l) (r₁ m n x d)
    simp only [Functor.map_comp, NatTrans.comp_app] at hr
    simp only [c, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [f₁.toFunctor.map_comp, Category.assoc, reassoc_of% ηB', reassoc_of% η₁, ← hb,
      reassoc_of% hr]
  have cl : ∀ (α : A) (m : M) (n : N) (x : K) (l : L),
      f₁.toFunctor.map ((bW.functor.map
              ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
                δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))).app l ≫
            δₗ (bW.functor.flip.obj l) α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) ≫
          δₗ f₁.toFunctor α
              ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ≫
            (α ⊴ₗ (c m n x l).hom) =
        (c (α ⊙ₗ m) n x l).hom ≫
          (bV.functor.map (δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m)).app l ≫
            δₗ (bV.functor.flip.obj l) α
              ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x)) := by
    intro α m n x l
    have h := ηl α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) l
    have hn := δₗ_naturality_right (bV.functor.flip.obj l) α (e₁ m n x).hom
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at hn
    have he := congrArg (fun t => (bV.functor.map t).app l) (l₁ α m n x)
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc] at he
    have hu : ∀ {ξ' : X} (f : ξ' ⟶ α ⊙ₗ (bX.functor.obj ((bP.functor.obj m).obj n)).obj x),
        f₁.toFunctor.map ((bW.functor.map f).app l) ≫
            (η (α ⊙ₗ (bX.functor.obj ((bP.functor.obj m).obj n)).obj x) l).hom =
          (η ξ' l).hom ≫ (bV.functor.map (a₁.toFunctor.map f)).app l := fun f => η₁ f l
    simp only [BimoduleFunctor.id_obj] at h
    simp only [c, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [f₁.toFunctor.map_comp, Category.assoc, reassoc_of% h, reassoc_of% hu]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    erw [← hn, reassoc_of% he]
    rfl
  have cr : ∀ (m : M) (n : N) (x : K) (l : L) (ε : E),
      f₁.toFunctor.map
            (δᵣ (bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) l ε) ≫
          δᵣ f₁.toFunctor
              ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ε ≫
            ((c m n x l).hom ⊵ᵣ ε) =
        (c m n x (l ⊙ᵣ ε)).hom ≫
          δᵣ (bV.functor.obj ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x))) l ε := by
    intro m n x l ε
    simp only [c, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc,
      MonoidalRightAction.comp_actionHomLeft]
    rw [reassoc_of% ηr', hV.2.1 (e₁ m n x).hom l ε]
  -- the comparisons `f₃ (a₂ ((m ⊠ q) ⊠ l)) ≅ m ⊠ a₃ (q ⊠ l)`
  let g := a₂.comp f₃
  let σ : ∀ (m : M) (q : Q) (l : L),
      g.toFunctor.obj ((bV.functor.obj ((bY.functor.obj m).obj q)).obj l) ≅
        (bZ.functor.obj m).obj (a₃.toFunctor.obj ((bU.functor.obj q).obj l)) :=
    fun m q l => f₃.toFunctor.mapIso (e₂ m q l) ≪≫ ρ m ((bU.functor.obj q).obj l)
  have ρ₂ : ∀ (m : M) {z z' : U} (t : z ⟶ z'),
      f₃.toFunctor.map ((bT.functor.obj m).map t) ≫ (ρ m z').hom =
        (ρ m z).hom ≫ (bZ.functor.obj m).map (a₃.toFunctor.map t) :=
    fun m _ _ t => by simpa using ρnat (𝟙 m) t
  have ρB' : ∀ (m : M) (β : B) (z : U),
      f₃.toFunctor.map (bT.balancing m β z).hom ≫ (ρ m (β ⊙ₗ z)).hom ≫
          (bZ.functor.obj m).map (δₗ a₃.toFunctor β z) =
        (ρ (m ⊙ᵣ β) z).hom ≫ (bZ.balancing m β (a₃.toFunctor.obj z)).hom := by
    intro m β z
    have h := ρB m β z
    simp only [BimoduleFunctor.δᵣ_id, BimoduleFunctor.id_obj, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp] at h
    exact h
  have ρl' : ∀ (α : A) (m : M) (z : U),
      f₃.toFunctor.map (δₗ (bT.functor.flip.obj z) α m) ≫
          δₗ f₃.toFunctor α ((bT.functor.obj m).obj z) ≫ (α ⊴ₗ (ρ m z).hom) =
        (ρ (α ⊙ₗ m) z).hom ≫ δₗ (bZ.functor.flip.obj (a₃.toFunctor.obj z)) α m := by
    intro α m z
    have h := ρl α m z
    simp only [BimoduleFunctor.δₗ_id, BimoduleFunctor.id_obj, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp] at h
    exact h
  have ρr' : ∀ (m : M) (z : U) (ε : E),
      f₃.toFunctor.map (δᵣ (bT.functor.obj m) z ε) ≫
          δᵣ f₃.toFunctor ((bT.functor.obj m).obj z) ε ≫ ((ρ m z).hom ⊵ᵣ ε) =
        (ρ m (z ⊙ᵣ ε)).hom ≫ (bZ.functor.obj m).map (δᵣ a₃.toFunctor z ε) ≫
          δᵣ (bZ.functor.obj m) (a₃.toFunctor.obj z) ε :=
    fun m z ε => ρr m z ε
  have σ_nat : ∀ {m m' : M} {q q' : Q} {l l' : L} (f : m ⟶ m') (t : q ⟶ q') (j : l ⟶ l'),
      g.toFunctor.map ((bV.functor.map ((bY.functor.map f).app q ≫
              (bY.functor.obj m').map t)).app l ≫
            (bV.functor.obj ((bY.functor.obj m').obj q')).map j) ≫ (σ m' q' l').hom =
        (σ m q l).hom ≫
          (bZ.functor.map f).app (a₃.toFunctor.obj ((bU.functor.obj q).obj l)) ≫
            (bZ.functor.obj m').map (a₃.toFunctor.map ((bU.functor.map t).app l ≫
              (bU.functor.obj q').map j)) := by
    intro m m' q q' l l' f t j
    have h := ρnat f ((bU.functor.map t).app l ≫ (bU.functor.obj q').map j)
    change f₃.toFunctor.map (a₂.toFunctor.map _) ≫ f₃.toFunctor.map (e₂ m' q' l').hom ≫
        (ρ m' ((bU.functor.obj q').obj l')).hom =
      (f₃.toFunctor.map (e₂ m q l).hom ≫ (ρ m ((bU.functor.obj q).obj l)).hom) ≫ _
    rw [← f₃.toFunctor.map_comp_assoc, nat₂, f₃.toFunctor.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg _ h
  have σB : ∀ (m : M) (β : B) (q : Q) (l : L),
      g.toFunctor.map ((bV.functor.map (bY.balancing m β q).hom).app l) ≫
          (σ m (β ⊙ₗ q) l).hom ≫
            (bZ.functor.obj m).map (a₃.toFunctor.map (δₗ (bU.functor.flip.obj l) β q)) ≫
              (bZ.functor.obj m).map (δₗ a₃.toFunctor β ((bU.functor.obj q).obj l)) =
        (σ (m ⊙ᵣ β) q l).hom ≫
          (bZ.balancing m β (a₃.toFunctor.obj ((bU.functor.obj q).obj l))).hom := by
    intro m β q l
    have h : f₃.toFunctor.map ((bT.functor.obj m).map (δₗ (bU.functor.flip.obj l) β q)) ≫
          (ρ m (β ⊙ₗ (bU.functor.obj q).obj l)).hom =
        (ρ m ((bU.functor.obj (β ⊙ₗ q)).obj l)).hom ≫
          (bZ.functor.obj m).map (a₃.toFunctor.map (δₗ (bU.functor.flip.obj l) β q)) :=
      ρ₂ m _
    change f₃.toFunctor.map (a₂.toFunctor.map
          ((bV.functor.map (bY.balancing m β q).hom).app l)) ≫
        (f₃.toFunctor.map (e₂ m (β ⊙ₗ q) l).hom ≫
          (ρ m ((bU.functor.obj (β ⊙ₗ q)).obj l)).hom) ≫ _ =
      (f₃.toFunctor.map (e₂ (m ⊙ᵣ β) q l).hom ≫
          (ρ (m ⊙ᵣ β) ((bU.functor.obj q).obj l)).hom) ≫ _
    simp only [Category.assoc]
    rw [← reassoc_of% h, ← f₃.toFunctor.map_comp_assoc, ← f₃.toFunctor.map_comp_assoc,
      Category.assoc, B₂ m β q l, f₃.toFunctor.map_comp, Category.assoc, ρB']
  have σC : ∀ (m : M) (q : Q) (d : D) (l : L),
      g.toFunctor.map ((bV.functor.map (δᵣ (bY.functor.obj m) q d)).app l ≫
            (bV.balancing ((bY.functor.obj m).obj q) d l).hom) ≫ (σ m q (d ⊙ₗ l)).hom =
        (σ m (q ⊙ᵣ d) l).hom ≫
          (bZ.functor.obj m).map (a₃.toFunctor.map (bU.balancing q d l).hom) := by
    intro m q d l
    change f₃.toFunctor.map (a₂.toFunctor.map _) ≫ f₃.toFunctor.map (e₂ m q (d ⊙ₗ l)).hom ≫
        (ρ m ((bU.functor.obj q).obj (d ⊙ₗ l))).hom =
      (f₃.toFunctor.map (e₂ m (q ⊙ᵣ d) l).hom ≫
          (ρ m ((bU.functor.obj (q ⊙ᵣ d)).obj l)).hom) ≫ _
    rw [← f₃.toFunctor.map_comp_assoc, C₂, f₃.toFunctor.map_comp, Category.assoc,
      Category.assoc, ρ₂]
  have σl : ∀ (α : A) (m : M) (q : Q) (l : L),
      g.toFunctor.map ((bV.functor.map (δₗ (bY.functor.flip.obj q) α m)).app l ≫
            δₗ (bV.functor.flip.obj l) α ((bY.functor.obj m).obj q)) ≫
          δₗ g.toFunctor α ((bV.functor.obj ((bY.functor.obj m).obj q)).obj l) ≫
            (α ⊴ₗ (σ m q l).hom) =
        (σ (α ⊙ₗ m) q l).hom ≫
          δₗ (bZ.functor.flip.obj (a₃.toFunctor.obj ((bU.functor.obj q).obj l))) α m := by
    intro α m q l
    change f₃.toFunctor.map (a₂.toFunctor.map _) ≫
        (f₃.toFunctor.map (δₗ a₂.toFunctor α ((bV.functor.obj ((bY.functor.obj m).obj q)).obj l)) ≫
          δₗ f₃.toFunctor α
            (a₂.toFunctor.obj ((bV.functor.obj ((bY.functor.obj m).obj q)).obj l))) ≫
          (α ⊴ₗ (f₃.toFunctor.map (e₂ m q l).hom ≫ (ρ m ((bU.functor.obj q).obj l)).hom)) =
      (f₃.toFunctor.map (e₂ (α ⊙ₗ m) q l).hom ≫
          (ρ (α ⊙ₗ m) ((bU.functor.obj q).obj l)).hom) ≫ _
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, ← δₗ_naturality_right_assoc,
      ← f₃.toFunctor.map_comp_assoc, ← f₃.toFunctor.map_comp_assoc, Category.assoc,
      l₂ α m q l, f₃.toFunctor.map_comp, Category.assoc, Category.assoc, ρl']
  have σr : ∀ (m : M) (q : Q) (l : L) (ε : E),
      g.toFunctor.map (δᵣ (bV.functor.obj ((bY.functor.obj m).obj q)) l ε) ≫
          δᵣ g.toFunctor ((bV.functor.obj ((bY.functor.obj m).obj q)).obj l) ε ≫
            ((σ m q l).hom ⊵ᵣ ε) =
        (σ m q (l ⊙ᵣ ε)).hom ≫
          (bZ.functor.obj m).map (a₃.toFunctor.map (δᵣ (bU.functor.obj q) l ε)) ≫
            (bZ.functor.obj m).map (δᵣ a₃.toFunctor ((bU.functor.obj q).obj l) ε) ≫
              δᵣ (bZ.functor.obj m) (a₃.toFunctor.obj ((bU.functor.obj q).obj l)) ε := by
    intro m q l ε
    change f₃.toFunctor.map (a₂.toFunctor.map _) ≫
        (f₃.toFunctor.map (δᵣ a₂.toFunctor ((bV.functor.obj ((bY.functor.obj m).obj q)).obj l) ε) ≫
          δᵣ f₃.toFunctor
            (a₂.toFunctor.obj ((bV.functor.obj ((bY.functor.obj m).obj q)).obj l)) ε) ≫
          ((f₃.toFunctor.map (e₂ m q l).hom ≫ (ρ m ((bU.functor.obj q).obj l)).hom) ⊵ᵣ ε) =
      (f₃.toFunctor.map (e₂ m q (l ⊙ᵣ ε)).hom ≫
          (ρ m ((bU.functor.obj q).obj (l ⊙ᵣ ε))).hom) ≫ _
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, ← δᵣ_naturality_left_assoc,
      ← f₃.toFunctor.map_comp_assoc, ← f₃.toFunctor.map_comp_assoc, Category.assoc,
      r₂ m q l ε, f₃.toFunctor.map_comp, f₃.toFunctor.map_comp, Category.assoc, Category.assoc,
      Category.assoc, ρr', reassoc_of% ρ₂]
  -- the composite comparison
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m m' n n' x x' l l' f v u j
    change g.toFunctor.map (f₁.toFunctor.map _) ≫ g.toFunctor.map (c m' n' x' l').hom ≫
        (σ m' ((bQ.functor.obj n').obj x') l').hom ≫
          (bZ.functor.obj m').map (e₃ n' x' l').hom =
      (g.toFunctor.map (c m n x l).hom ≫ (σ m ((bQ.functor.obj n).obj x) l).hom ≫
          (bZ.functor.obj m).map (e₃ n x l).hom) ≫ _
    rw [← g.toFunctor.map_comp_assoc, c_nat f v u j, g.toFunctor.map_comp, Category.assoc,
      reassoc_of% σ_nat, ← (bZ.functor.obj m').map_comp, nat₃ v u j,
      (bZ.functor.obj m').map_comp, ← (bZ.functor.map f).naturality_assoc, Category.assoc,
      Category.assoc]
  · intro m β n x l
    have hz : (bZ.functor.obj (m ⊙ᵣ β)).map (e₃ n x l).hom ≫
          (bZ.balancing m β ((bS.functor.obj n).obj ((bR.functor.obj x).obj l))).hom =
        (bZ.balancing m β (a₃.toFunctor.obj
            ((bU.functor.obj ((bQ.functor.obj n).obj x)).obj l))).hom ≫
          (bZ.functor.obj m).map (β ⊴ₗ (e₃ n x l).hom) := by
      simpa using bZ.balancing_naturality (𝟙 m) (𝟙 β) (e₃ n x l).hom
    have he := congrArg (bZ.functor.obj m).map (l₃ β n x l)
    simp only [Functor.map_comp, Category.assoc] at he
    have hσ : g.toFunctor.map
          ((bV.functor.map ((bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n))).app l) ≫
          (σ m (β ⊙ₗ (bQ.functor.obj n).obj x) l).hom =
        (σ m ((bQ.functor.obj (β ⊙ₗ n)).obj x) l).hom ≫
          (bZ.functor.obj m).map (a₃.toFunctor.map
            ((bU.functor.map (δₗ (bQ.functor.flip.obj x) β n)).app l)) := by
      simpa using σ_nat (𝟙 m) (δₗ (bQ.functor.flip.obj x) β n) (𝟙 l)
    change g.toFunctor.map (f₁.toFunctor.map _) ≫
        (g.toFunctor.map (c m (β ⊙ₗ n) x l).hom ≫
          (σ m ((bQ.functor.obj (β ⊙ₗ n)).obj x) l).hom ≫
            (bZ.functor.obj m).map (e₃ (β ⊙ₗ n) x l).hom) ≫ _ =
      (g.toFunctor.map (c (m ⊙ᵣ β) n x l).hom ≫
          (σ (m ⊙ᵣ β) ((bQ.functor.obj n).obj x) l).hom ≫
            (bZ.functor.obj (m ⊙ᵣ β)).map (e₃ n x l).hom) ≫ _
    simp only [Category.assoc]
    rw [← he, ← reassoc_of% hσ, ← g.toFunctor.map_comp_assoc, ← g.toFunctor.map_comp_assoc,
      Category.assoc, cB, g.toFunctor.map_comp, Category.assoc, reassoc_of% σB, hz]
  · intro m n γ x l
    have he := congrArg (bZ.functor.obj m).map (B₃ n γ x l)
    simp only [Functor.map_comp] at he
    have hσ : g.toFunctor.map
          ((bV.functor.map ((bY.functor.obj m).map (bQ.balancing n γ x).hom)).app l) ≫
          (σ m ((bQ.functor.obj n).obj (γ ⊙ₗ x)) l).hom =
        (σ m ((bQ.functor.obj (n ⊙ᵣ γ)).obj x) l).hom ≫
          (bZ.functor.obj m).map (a₃.toFunctor.map
            ((bU.functor.map (bQ.balancing n γ x).hom).app l)) := by
      simpa using σ_nat (𝟙 m) (bQ.balancing n γ x).hom (𝟙 l)
    change g.toFunctor.map (f₁.toFunctor.map _) ≫
        (g.toFunctor.map (c m n (γ ⊙ₗ x) l).hom ≫
          (σ m ((bQ.functor.obj n).obj (γ ⊙ₗ x)) l).hom ≫
            (bZ.functor.obj m).map (e₃ n (γ ⊙ₗ x) l).hom) ≫ _ =
      (g.toFunctor.map (c m (n ⊙ᵣ γ) x l).hom ≫
          (σ m ((bQ.functor.obj (n ⊙ᵣ γ)).obj x) l).hom ≫
            (bZ.functor.obj m).map (e₃ (n ⊙ᵣ γ) x l).hom) ≫ _
    simp only [Category.assoc]
    rw [← g.toFunctor.map_comp_assoc, cC, g.toFunctor.map_comp, Category.assoc,
      reassoc_of% hσ, he]
  · intro m n x d l
    have he := congrArg (bZ.functor.obj m).map (C₃ n x d l)
    simp only [Functor.map_comp, Category.assoc] at he
    have hσ : g.toFunctor.map
          ((bV.functor.map ((bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d))).app l) ≫
          (σ m ((bQ.functor.obj n).obj x ⊙ᵣ d) l).hom =
        (σ m ((bQ.functor.obj n).obj (x ⊙ᵣ d)) l).hom ≫
          (bZ.functor.obj m).map (a₃.toFunctor.map
            ((bU.functor.map (δᵣ (bQ.functor.obj n) x d)).app l)) := by
      simpa using σ_nat (𝟙 m) (δᵣ (bQ.functor.obj n) x d) (𝟙 l)
    change g.toFunctor.map (f₁.toFunctor.map _) ≫
        g.toFunctor.map (c m n x (d ⊙ₗ l)).hom ≫
          (σ m ((bQ.functor.obj n).obj x) (d ⊙ₗ l)).hom ≫
            (bZ.functor.obj m).map (e₃ n x (d ⊙ₗ l)).hom =
      (g.toFunctor.map (c m n (x ⊙ᵣ d) l).hom ≫
          (σ m ((bQ.functor.obj n).obj (x ⊙ᵣ d)) l).hom ≫
            (bZ.functor.obj m).map (e₃ n (x ⊙ᵣ d) l).hom) ≫ _
    rw [← g.toFunctor.map_comp_assoc, cD, g.toFunctor.map_comp, Category.assoc,
      g.toFunctor.map_comp, Category.assoc, reassoc_of% σC, reassoc_of% hσ, he, Category.assoc,
      Category.assoc]
  · intro α m n x l
    have hz := hZ.1 α m (e₃ n x l).hom
    change g.toFunctor.map (f₁.toFunctor.map _) ≫
        (g.toFunctor.map (δₗ f₁.toFunctor α
            ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l)) ≫
          δₗ g.toFunctor α (f₁.toFunctor.obj
            ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l))) ≫
          (α ⊴ₗ (g.toFunctor.map (c m n x l).hom ≫
            (σ m ((bQ.functor.obj n).obj x) l).hom ≫
              (bZ.functor.obj m).map (e₃ n x l).hom)) =
      (g.toFunctor.map (c (α ⊙ₗ m) n x l).hom ≫
          (σ (α ⊙ₗ m) ((bQ.functor.obj n).obj x) l).hom ≫
            (bZ.functor.obj (α ⊙ₗ m)).map (e₃ n x l).hom) ≫ _
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [← δₗ_naturality_right_assoc, ← g.toFunctor.map_comp_assoc,
      ← g.toFunctor.map_comp_assoc, Category.assoc, cl, g.toFunctor.map_comp, Category.assoc,
      reassoc_of% σl, hz]
  · intro m n x l ε
    have he := congrArg (bZ.functor.obj m).map (r₃ n x l ε)
    simp only [Functor.map_comp] at he
    have hz := δᵣ_naturality_left (bZ.functor.obj m) (e₃ n x l).hom ε
    change g.toFunctor.map (f₁.toFunctor.map _) ≫
        (g.toFunctor.map (δᵣ f₁.toFunctor
            ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ε) ≫
          δᵣ g.toFunctor (f₁.toFunctor.obj
            ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l)) ε) ≫
          ((g.toFunctor.map (c m n x l).hom ≫
            (σ m ((bQ.functor.obj n).obj x) l).hom ≫
              (bZ.functor.obj m).map (e₃ n x l).hom) ⊵ᵣ ε) =
      (g.toFunctor.map (c m n x (l ⊙ᵣ ε)).hom ≫
          (σ m ((bQ.functor.obj n).obj x) (l ⊙ᵣ ε)).hom ≫
            (bZ.functor.obj m).map (e₃ n x (l ⊙ᵣ ε)).hom) ≫ _
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [← δᵣ_naturality_left_assoc, ← g.toFunctor.map_comp_assoc,
      ← g.toFunctor.map_comp_assoc, Category.assoc, cr, g.toFunctor.map_comp, Category.assoc,
      reassoc_of% σr, ← hz, reassoc_of% he]

end Whisker

namespace FinBimodCat

variable {A B C D E : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B} {N : FinBimodCat k B C}
  {K : FinBimodCat k C D} {L : FinBimodCat k D E} {P : FinBimodCat k A C}
  {X Y : FinBimodCat k A D} {Q : FinBimodCat k B D} {R : FinBimodCat k C E}
  {U S : FinBimodCat k B E} {W O V T Z : FinBimodCat k A E}

/-- The pentagon: the two chains of associators from `((M ⊠ N) ⊠ K) ⊠ L` to
`M ⊠ (N ⊠ (K ⊠ L))` have isomorphic composites. -/
theorem Composite.IsAssociator.pentagon {cP : Composite M N P} {cX : Composite P K X}
    {cW : Composite X L W} {cR : Composite K L R} {cO : Composite P R O} {cS : Composite N R S}
    {cZ : Composite M S Z} {cQ : Composite N K Q} {cY : Composite M Q Y} {cV : Composite Y L V}
    {cU : Composite Q L U} {cT : Composite M U T}
    {a₁ : W ⟶ O} (h₁ : Composite.IsAssociator cX cW cR cO a₁)
    {a₂ : O ⟶ Z} (h₂ : Composite.IsAssociator cP cO cS cZ a₂)
    {b₁ : X ⟶ Y} (k₁ : Composite.IsAssociator cP cX cQ cY b₁)
    {f₁ : W ⟶ V} (l₁ : cW.IsInduced cV b₁ (𝟙 L) f₁)
    {b₂ : V ⟶ T} (k₂ : Composite.IsAssociator cY cV cU cT b₂)
    {b₃ : U ⟶ S} (k₃ : Composite.IsAssociator cQ cU cR cS b₃)
    {f₃ : T ⟶ Z} (l₃ : cT.IsInduced cZ (𝟙 M) b₃ f₃) :
    Nonempty (f₁ ≫ b₂ ≫ f₃ ≅ a₁ ≫ a₂) := by
  obtain ⟨e₁, he₁⟩ := TensorCat.IsAssociator.exists_isAssociatorIso h₁
  obtain ⟨e₂, he₂⟩ := TensorCat.IsAssociator.exists_isAssociatorIso h₂
  obtain ⟨e₁', he₁'⟩ := TensorCat.IsAssociator.exists_isAssociatorIso k₁
  obtain ⟨e₂', he₂'⟩ := TensorCat.IsAssociator.exists_isAssociatorIso k₂
  obtain ⟨e₃', he₃'⟩ := TensorCat.IsAssociator.exists_isAssociatorIso k₃
  obtain ⟨η, hη⟩ := l₁
  obtain ⟨ρ, hρ⟩ := l₃
  have ht := IsAssociatorIso.isQuadBracketingIso_whisker cV.isBimoduleBalanced
    cZ.isBimoduleBalanced he₁' hη he₂' he₃' hρ
  have hs := IsAssociatorIso.isQuadBracketingIso_comp he₁ he₂
  exact IsQuadBracketingIso.nonempty_iso cP.isRelativeDeligneProduct cX.isRelativeDeligneProduct
    cW.isRelativeDeligneProduct Z.isFiniteAbelian.abelian (fun γ => P.rightAction_bilinear.1 γ)
    (fun d => X.rightAction_bilinear.1 d) (fun α => W.leftAction_bilinear.1 α)
    (fun ε => W.rightAction_bilinear.1 ε) (fun α => Z.leftAction_bilinear.1 α)
    (fun ε => Z.rightAction_bilinear.1 ε) ht hs

end FinBimodCat

end TensorCat
