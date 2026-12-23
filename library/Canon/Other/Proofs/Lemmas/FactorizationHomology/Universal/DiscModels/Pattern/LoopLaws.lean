import Canon.Other.Proofs.Lemmas.Category.Pattern.LoopModules
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.LoopOperation

/-!
# The laws of the loops of three standard discs

A cocone carries the loops of the standard families of two and three discs to the value at one
disc. A loop of the first of three discs is that of two discs with the others in one, up to the
associator; exchanged by half turns it is conjugated by the braiding. Equations between such classes
of loops give the relations of the operations on the maps out of products.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main definitions

* `Canon.DiscCocone.IsFrontLoop`: a loop of three discs moving the first as a loop of two does.
* `Canon.DiscCocone.mapOperation`: a map at one disc, on the maps out.
* `Canon.DiscCocone.tripleLoop`: the action of a motion of three discs at one disc.
* `Canon.DiscCocone.loopTurn`, `Canon.DiscCocone.loopTurnBack`: half turns of the first two of
  three discs.

## Main results

* `Canon.DiscCocone.loopMap_unit`, `Canon.DiscCocone.tripleLoop_pair`,
  `Canon.DiscCocone.tripleLoop_front`, `Canon.DiscCocone.tripleLoop_beneath`
* `Canon.DiscCocone.loopOperation_unit`, `Canon.DiscCocone.loopOperation_tensor`
* `Canon.DiscCocone.loopOperation_unlinked`, `Canon.DiscCocone.loopOperation_nested`,
  `Canon.DiscCocone.loopOperation_linked`
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.DiscCocone

universe w v u uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {e₁ : DiscEmbeddings o 1}

open ModuleCocone (standard)

variable (e₁) in
/-- The half turn of the first two of three standard discs, to the exchanged family. -/
def loopTurn :
    standard e₁ 3 ⟶
      (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).obj
        (standard e₁ 3) :=
  Path.Homotopic.Quotient.mk ((DiscMotion.halfTurn 1).path (standard e₁ 2).as
    (DiscMotion.halfTurn_zero _) (DiscMotion.halfTurn_one _))

omit [MonoidalCategory A] [BraidedCategory A] in
theorem relabel_swapFirst_twice {r : ℕ} (x : DiscEmbeddings o (r + 2)) :
    (DiscConfiguration.relabel (swapFirst r)).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp x) = x := by
  rw [← DiscConfiguration.relabel_mul_precomp,
    show swapFirst r * swapFirst r = 1 from Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)),
    DiscConfiguration.relabel_one_precomp]

variable (e₁) in
/-- The half turn of the first two of three exchanged discs, back to the standard family. -/
def loopTurnBack :
    (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).obj
        (standard e₁ 3) ⟶ standard e₁ 3 :=
  (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map (loopTurn e₁) ≫
    eqToHom (congrArg FundamentalGroupoid.mk (relabel_swapFirst_twice (standard e₁ 3).as))

variable (e₁) in
/-- Three standard discs straightened to the family in which the last two are in one. -/
def loopShift :
    standard e₁ 3 ⟶
      (FundamentalGroupoid.map (DiscConfiguration.relabel (rotateThree 0)).precomp).obj
        ((FundamentalGroupoid.map (DiscConfiguration.pair 1).precomp).obj
          ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 0)).precomp).obj
            (standard e₁ 2))) :=
  Path.Homotopic.Quotient.mk ((DiscMotion.assoc 0).path e₁
    (DiscMotion.assoc_zero _) (DiscMotion.assoc_one _))

/-- A loop of three standard discs moves the first as a loop of two does, when the last two are
straightened into one. -/
def IsFrontLoop (p : standard e₁ 2 ⟶ standard e₁ 2) (q : standard e₁ 3 ⟶ standard e₁ 3) : Prop :=
  loopShift e₁ ≫
      (FundamentalGroupoid.map (DiscConfiguration.relabel (rotateThree 0)).precomp).map
        ((FundamentalGroupoid.map (DiscConfiguration.pair 1).precomp).map
          ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 0)).precomp).map p)) =
    q ≫ loopShift e₁

variable (e₁) in
/-- A loop of three standard discs exchanged and conjugated by half turns. -/
def beneathLoop (q : standard e₁ 3 ⟶ standard e₁ 3) : standard e₁ 3 ⟶ standard e₁ 3 :=
  inv (loopTurnBack e₁) ≫
    (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map q ≫
      loopTurnBack e₁

section Values

variable {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E] (τ : DiscCocone k A E o)

variable (e₁) in
/-- The value at the standard pair is that at one disc of the product. -/
def pairValueIso (x y : A) :
    ((τ.value 2).obj (standard e₁ 2)).obj (Fin.cons x (Fin.cons y Fin.elim0)) ≅
      (τ.oneDisc e₁).obj (x ⊗ y) :=
  DiscValue.fuseAt τ.fuse e₁ (Fin.cons x (Fin.cons y Fin.elim0)) ≪≫
    τ.value.cast rfl (merge_zero_eq_update _)

variable (e₁) in
/-- The value at three standard discs is that at one disc of the product. -/
def tripleValueIso (x y z : A) :
    ((τ.value 3).obj (standard e₁ 3)).obj (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))) ≅
      (τ.oneDisc e₁).obj ((x ⊗ y) ⊗ z) :=
  DiscValue.fuseAt τ.fuse (standard e₁ 2).as _ ≪≫ τ.pairValueIso e₁ (x ⊗ y) z

variable {τ}

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
private theorem tuple_eqToHom_apply {r : ℕ} {X X' : Fin r → A} (h : X = X') (i : Fin r) :
    (eqToHom h : X ⟶ X') i = eqToHom (congrFun h i) := by
  subst h
  rfl

theorem pairValueIso_hom (x y : A) :
    (τ.pairValueIso e₁ x y).hom =
      (τ.standardIso e₁ 2).hom.app (Fin.cons x (Fin.cons y Fin.elim0)) ≫
        (τ.oneDisc e₁).map (x ◁ (ρ_ y).hom) := by
  let X : Fin 2 → A := Fin.cons x (Fin.cons y Fin.elim0)
  let G := (τ.value 1).obj ⟨e₁⟩
  let U := ModuleCocone.entry A
  show (DiscValue.fuseAt τ.fuse e₁ X).hom ≫
      (τ.value.cast rfl (merge_zero_eq_update X)).hom =
    ((DiscValue.fuseAt τ.fuse e₁ X).hom ≫
      (G.map ((ModuleCocone.entryEvalIso A).inv.app ((DiscTuple.merge A 0).obj X)) ≫
          G.map (U.map (ρ_ (x ⊗ y)).inv)) ≫
        G.map (U.map (α_ x y (𝟙_ A)).hom)) ≫ G.map (U.map (x ◁ (ρ_ y).hom))
  simp only [Category.assoc, ← Functor.map_comp]
  refine congrArg ((DiscValue.fuseAt τ.fuse e₁ X).hom ≫ ·) ?_
  have h : (ρ_ (x ⊗ y)).inv ≫ (α_ x y (𝟙_ A)).hom ≫ x ◁ (ρ_ y).hom = 𝟙 _ := by simp
  let e := (ModuleCocone.entryEvalIso A).inv.app ((DiscTuple.merge A 0).obj X)
  refine Eq.trans ?_ (congrArg (fun t => G.map (e ≫ t))
    ((congrArg U.map h).symm.trans (U.map_comp _ _)))
  refine (eqToHom_map G (merge_zero_eq_update X)).symm.trans (congrArg G.map ?_)
  refine funext fun i => ?_
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  rw [tuple_eqToHom_apply]
  show _ = (ModuleCocone.entryEvalIso A).inv.app ((DiscTuple.merge A 0).obj X) 0 ≫
    U.map (𝟙 (x ⊗ y)) 0
  simp [U, X, ModuleCocone.entryEvalIso, ModuleCocone.entry, DiscTuple.update]
  exact (Category.comp_id _).symm

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Transformations of values commute with a renaming of the labels. -/
theorem _root_.Canon.DiscValue.map_app_cast {r : ℕ} {x y : DiscEmbeddings o r}
    {V : DiscValue A E o}
    (f : (V r).obj ⟨x⟩ ⟶ (V r).obj ⟨y⟩) {X X' : Fin r → A} (h : X = X') :
    f.app X ≫ (V.cast rfl h).hom = (V.cast rfl h).hom ≫ f.app X' := by
  subst h
  simp [DiscValue.cast]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
private theorem chain_naturality {P P' Q Q' R R' S S' T T' U U' V : E}
    {f : P ⟶ P'} {c : P ⟶ Q} {c' : P' ⟶ Q'} {f₁ : Q ⟶ Q'} {a : Q ⟶ R} {a' : Q' ⟶ R'}
    {f₂ : R ⟶ R'} {b : R ⟶ S} {b' : R' ⟶ S'} {f₃ : S ⟶ S'} {d : S ⟶ T} {d' : S' ⟶ T'}
    {f₄ : T ⟶ T'} {e : T ⟶ U} {e' : T' ⟶ U'} {f₅ : U ⟶ U'} {g : U ⟶ V} {g' : U' ⟶ V} {f₆ : V ⟶ V}
    (h₁ : f ≫ c' = c ≫ f₁) (h₂ : f₁ ≫ a' = a ≫ f₂) (h₃ : f₂ ≫ b' = b ≫ f₃)
    (h₄ : f₃ ≫ d' = d ≫ f₄) (h₅ : f₄ ≫ e' = e ≫ f₅) (h₆ : f₅ ≫ g' = g ≫ f₆) :
    f ≫ c' ≫ a' ≫ b' ≫ d' ≫ e' ≫ g' = c ≫ a ≫ b ≫ d ≫ e ≫ g ≫ f₆ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, reassoc_of% h₅, h₆]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
private theorem square_front {P Q R T : E} {m : P ⟶ P} {M : P ⟶ Q} {r : Q ⟶ Q} {C : Q ⟶ R}
    {L : R ⟶ R} {c : P ⟶ T} {a : T ⟶ R} {a' : R ⟶ T} (h : M ≫ r = m ≫ M)
    (h₁ : M ≫ C = c ≫ a) (h₂ : r ≫ C = C ≫ L) (ha : a ≫ a' = 𝟙 T) :
    m ≫ c = c ≫ a ≫ L ≫ a' := by
  rw [← reassoc_of% h₁, ← reassoc_of% h₂, reassoc_of% h, reassoc_of% h₁, ha, Category.comp_id]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
private theorem conj_trans {P Q R : E} (f : P ≅ Q) (g : Q ≅ R) {m : P ⟶ P} {n : Q ⟶ Q}
    (h : m ≫ f.hom = f.hom ≫ n) : (f ≪≫ g).inv ≫ m ≫ (f ≪≫ g).hom = g.inv ≫ n ≫ g.hom := by
  simp [reassoc_of% h]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
private theorem square_back {P Q R S T : E} (M : Q ≅ P) {r : Q ⟶ Q} {E₁ : Q ⟶ R} {n : R ⟶ R}
    {c : P ⟶ S} (c' : R ≅ T) (b : T ≅ S) (h : r ≫ E₁ = E₁ ≫ n)
    (h₁ : M.hom ≫ c = E₁ ≫ c'.hom ≫ b.hom) :
    (M.inv ≫ r ≫ M.hom) ≫ c = c ≫ b.inv ≫ (c'.inv ≫ n ≫ c'.hom) ≫ b.hom := by
  rw [← cancel_epi M.hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, h₁, reassoc_of% h₁, reassoc_of% h]

theorem mapIso_consIso_cast {a b : A} (f : a ≅ b)
    (ha : (Fin.cons a Fin.elim0 : Fin 1 → A) =
      (DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).obj a)
    (hb : (Fin.cons b Fin.elim0 : Fin 1 → A) =
      (DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).obj b) :
    (τ.value.mapIso e₁ (DiscTuple.consIso f Fin.elim0)).hom ≫ (τ.value.cast rfl hb).hom =
      (τ.value.cast rfl ha).hom ≫ (τ.oneDisc e₁).map f.hom := by
  let G := (τ.value 1).obj ⟨e₁⟩
  let U := DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)
  have hc {X X' : Fin 1 → A} (h : X = X') : (τ.value.cast (e := e₁) rfl h).hom =
      G.map (eqToHom h) :=
    (eqToHom_map G h).symm
  rw [hc, hc]
  show G.map (DiscTuple.consIso f Fin.elim0).hom ≫ _ = _ ≫ G.map (U.map f.hom)
  rw [← G.map_comp, ← G.map_comp]
  refine congrArg G.map (funext fun i => ?_)
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  show f.hom ≫ (eqToHom hb : _ ⟶ U.obj b) 0 = (eqToHom ha : _ ⟶ U.obj a) 0 ≫ U.map f.hom 0
  rw [tuple_eqToHom_apply, tuple_eqToHom_apply]
  simp [U, DiscTuple.update]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
private theorem shift_chain {P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ R R' : E} {f₁ : P₀ ⟶ P₁}
    {f₂ : P₁ ⟶ P₂} {m : P₂ ⟶ P₃} {t : P₀ ⟶ P₄} {a : P₄ ⟶ P₅} {b : P₅ ⟶ P₆} {c : P₆ ⟶ P₇}
    {d : P₇ ⟶ P₈} {e : P₈ ⟶ P₉} {e' : P₉ ⟶ P₃} {g : P₂ ⟶ R} {g' : P₃ ⟶ R'} {n : R ⟶ R'}
    (h : f₁ ≫ f₂ ≫ m = t ≫ a ≫ b ≫ c ≫ d ≫ e ≫ e') (h' : m ≫ g' = g ≫ n) :
    t ≫ a ≫ b ≫ c ≫ d ≫ e ≫ e' ≫ g' = (f₁ ≫ f₂ ≫ g) ≫ n := by
  rw [Category.assoc, Category.assoc, ← h', reassoc_of% h]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
private theorem turn_chain {P₀ P₁ P₂ P₃ P₄ R R' : E} {f : P₀ ⟶ P₁}
    {m : P₁ ⟶ P₂} {t : P₀ ⟶ P₃} {a : P₃ ⟶ P₄} {P₅ : E} {b : P₄ ⟶ P₅} {f' : P₅ ⟶ P₂}
    {g : P₁ ⟶ R} {g' : P₂ ⟶ R'} {n : R ⟶ R'}
    (h : f ≫ m = t ≫ a ≫ b ≫ f') (h' : m ≫ g' = g ≫ n) :
    t ≫ (a ≫ b) ≫ f' ≫ g' = (f ≫ g) ≫ n := by
  rw [Category.assoc, Category.assoc, ← h', reassoc_of% h]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
private theorem trans_square {P₁ P₂ P₃ Q₁ Q₂ Q₃ : E} {m : P₁ ⟶ Q₁} {f₁ : P₁ ⟶ P₂} {f₂ : Q₁ ⟶ Q₂}
    {g₁ : P₂ ⟶ P₃} {g₂ : Q₂ ⟶ Q₃} {n : P₂ ⟶ Q₂} {l : P₃ ⟶ Q₃}
    (h : m ≫ f₂ = f₁ ≫ n) (h' : n ≫ g₂ = g₁ ≫ l) : m ≫ f₂ ≫ g₂ = (f₁ ≫ g₁) ≫ l := by
  rw [reassoc_of% h, h', Category.assoc]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
private theorem back_chain {P₀ P₁ Q₀ Q₁ R₀ R₁ S T U : E} {f : P₀ ⟶ P₁} {a : P₀ ⟶ Q₀} {a' : P₁ ⟶ Q₁}
    {g : Q₀ ⟶ Q₁} {b : Q₀ ⟶ R₀} {b' : Q₁ ⟶ R₁} {n : R₀ ⟶ R₁} {c : R₁ ⟶ S} {d : S ⟶ T}
    {c₀ : R₀ ⟶ U} {β : U ⟶ T} (h₁ : f ≫ a' = a ≫ g) (h₂ : g ≫ b' = b ≫ n)
    (h₃ : n ≫ c ≫ d = c₀ ≫ β) : (f ≫ (a' ≫ b') ≫ c) ≫ d = (a ≫ b) ≫ c₀ ≫ β := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
private theorem turns_chain {P Q R S T : E} {h : P ⟶ Q} {r : Q ⟶ Q} {back : Q ⟶ P} {a : Q ⟶ R}
    {n : R ⟶ R} {c : P ⟶ S} {c' : R ≅ T} {b : S ⟶ T} {b' : T ⟶ S}
    (h₁ : h ≫ a ≫ c'.hom = c ≫ b) (h₂ : r ≫ a = a ≫ n) (h₃ : back ≫ c = a ≫ c'.hom ≫ b') :
    h ≫ r ≫ back ≫ c = c ≫ b ≫ c'.inv ≫ n ≫ c'.hom ≫ b' := by
  rw [h₃, reassoc_of% h₂, ← reassoc_of% h₁]
  simp

/-- The value at the pair is natural in the first object. -/
theorem pairValueIso_naturality {a b : A} (f : a ≅ b) (z : A) :
    (τ.value.mapIso (standard e₁ 2).as (DiscTuple.consIso f (Fin.cons z Fin.elim0))).hom ≫
        (τ.pairValueIso e₁ b z).hom =
      (τ.pairValueIso e₁ a z).hom ≫ (τ.oneDisc e₁).map (f.hom ▷ z) := by
  have h : (τ.value.mapIso (standard e₁ 2).as (DiscTuple.consIso f (Fin.cons z Fin.elim0))).hom ≫
        (DiscValue.fuseAt τ.fuse e₁ (Fin.cons b (Fin.cons z Fin.elim0))).hom =
      (DiscValue.fuseAt τ.fuse e₁ (Fin.cons a (Fin.cons z Fin.elim0))).hom ≫
        (τ.value.mapIso e₁ (DiscTuple.consIso (whiskerRightIso f z) Fin.elim0)).hom := by
    refine ((((τ.fuse 0).app ⟨e₁⟩).hom.naturality
      (DiscTuple.consIso f (Fin.cons z Fin.elim0)).hom)).trans (congrArg (_ ≫ ·) ?_)
    refine congrArg ((τ.value 1).obj ⟨e₁⟩).map (funext fun i => ?_)
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact tensorHom_id _ _
  exact trans_square h (mapIso_consIso_cast (whiskerRightIso f z) _ _)

theorem loopMap_eq (p : standard e₁ 2 ⟶ standard e₁ 2) (x y : A) :
    τ.loopMap p x y = (τ.pairValueIso e₁ x y).inv ≫
      ((τ.value 2).map p).app (Fin.cons x (Fin.cons y Fin.elim0)) ≫
        (τ.pairValueIso e₁ x y).hom := by
  let r : x ⊗ (y ⊗ 𝟙_ A) ≅ x ⊗ y := whiskerLeftIso x (ρ_ y)
  let t : ((τ.value 2).obj (standard e₁ 2)).obj (Fin.cons x (Fin.cons y Fin.elim0)) ≅
      (τ.oneDisc e₁).obj (x ⊗ (y ⊗ 𝟙_ A)) :=
    (τ.standardIso e₁ 2).app (Fin.cons x (Fin.cons y Fin.elim0))
  have he : τ.pairValueIso e₁ x y = t ≪≫ (τ.oneDisc e₁).mapIso r :=
    Iso.ext (pairValueIso_hom x y)
  show ((τ.oneDisc e₁).mapIso r).inv ≫ (t.inv ≫ _ ≫ t.hom) ≫
    ((τ.oneDisc e₁).mapIso r).hom = _
  simp only [he, Iso.trans_inv, Iso.trans_hom, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))

variable (τ) in
/-- A motion of three standard discs, on the value at one disc of a product. -/
def tripleLoop (q : standard e₁ 3 ⟶ standard e₁ 3) (x y z : A) :
    (τ.oneDisc e₁).obj ((x ⊗ y) ⊗ z) ⟶ (τ.oneDisc e₁).obj ((x ⊗ y) ⊗ z) :=
  (τ.tripleValueIso e₁ x y z).inv ≫
    ((τ.value 3).map q).app _ ≫ (τ.tripleValueIso e₁ x y z).hom

theorem tripleLoop_comp (q q' : standard e₁ 3 ⟶ standard e₁ 3) (x y z : A) :
    τ.tripleLoop (q ≫ q') x y z = τ.tripleLoop q x y z ≫ τ.tripleLoop q' x y z := by
  simp [tripleLoop]

/-- A loop which disappears when the first disc is forgotten is trivial at the unit. -/
theorem loopMap_unit (p : standard e₁ 2 ⟶ standard e₁ 2)
    (hp : (FundamentalGroupoid.map (DiscConfiguration.drop 1).precomp).map p = 𝟙 _) (y : A) :
    τ.loopMap p (𝟙_ A) y = 𝟙 _ := by
  have h := congr_app ((τ.unit 1).hom.naturality p) (Fin.cons y Fin.elim0)
  have h' : ((τ.value 2).map p).app (Fin.cons (𝟙_ A) (Fin.cons y Fin.elim0)) = 𝟙 _ := by
    let u := DiscValue.unitAt τ.unit (standard e₁ 2).as (Fin.cons y Fin.elim0)
    refine (cancel_epi u.hom).1 (Eq.trans h.symm ?_)
    simp only [Functor.comp_map, hp, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  rw [loopMap_eq, h', Category.id_comp, Iso.inv_hom_id]

/-- The image of a loop of two discs with the first split is that loop at the product. -/
theorem tripleLoop_pair (p : standard e₁ 2 ⟶ standard e₁ 2) (x y z : A) :
    τ.tripleLoop ((FundamentalGroupoid.map (DiscConfiguration.pair 1).precomp).map p) x y z =
      τ.loopMap p (x ⊗ y) z := by
  have h := congr_app ((τ.fuse 1).hom.naturality p) (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0)))
  simp only [NatTrans.comp_app] at h
  rw [loopMap_eq]
  exact conj_trans (DiscValue.fuseAt τ.fuse (standard e₁ 2).as
    (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0)))) (τ.pairValueIso e₁ (x ⊗ y) z) h

variable (τ) in
/-- Three standard discs with the last two in one, at one disc. -/
def shiftedValueIso (x y z : A) :
    τ.value.obj ((DiscConfiguration.relabel (rotateThree 0)).precomp
        ((DiscConfiguration.pair 1).precomp
          ((DiscConfiguration.relabel (swapFirst 0)).precomp (standard e₁ 2).as)))
      (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))) ≅ (τ.oneDisc e₁).obj (x ⊗ (y ⊗ z)) :=
  τ.value.cast rfl (DiscTuple.cons_rotateThree x y z Fin.elim0) ≪≫
    DiscValue.relabelAt (τ.relabel (rotateThree 0)) _ _ ≪≫
    DiscValue.fuseAt τ.fuse _ _ ≪≫
    τ.value.cast rfl (X' := Fin.cons x (Fin.cons (y ⊗ z) Fin.elim0) ∘ swapFirst 0)
      (DiscTuple.cons_swapFirst _ _ _) ≪≫
    DiscValue.relabelAt (τ.relabel (swapFirst 0)) _ _ ≪≫ τ.pairValueIso e₁ x (y ⊗ z)

theorem shiftedValueIso_naturality (p : standard e₁ 2 ⟶ standard e₁ 2) (x y z : A) :
    ((τ.value 3).map ((FundamentalGroupoid.map
        (DiscConfiguration.relabel (rotateThree 0)).precomp).map
        ((FundamentalGroupoid.map (DiscConfiguration.pair 1).precomp).map
          ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 0)).precomp).map p)))).app
        (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))) ≫ (τ.shiftedValueIso x y z).hom =
      (τ.shiftedValueIso x y z).hom ≫ τ.loopMap p x (y ⊗ z) := by
  let S₂ : FundamentalGroupoid (DiscEmbeddings o 2) ⥤ FundamentalGroupoid (DiscEmbeddings o 2) :=
    FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 0)).precomp
  let T : FundamentalGroupoid (DiscEmbeddings o 2) ⥤ FundamentalGroupoid (DiscEmbeddings o 3) :=
    FundamentalGroupoid.map (DiscConfiguration.pair 1).precomp
  let X : Fin 3 → A := Fin.cons y (Fin.cons z (Fin.cons x Fin.elim0))
  let Y : Fin 2 → A := Fin.cons x (Fin.cons (y ⊗ z) Fin.elim0)
  have h₁ := congr_app ((τ.relabel (rotateThree 0)).hom.naturality (T.map (S₂.map p))) X
  have h₂ := congr_app ((τ.fuse 1).hom.naturality (S₂.map p)) X
  have h₃ := congr_app ((τ.relabel (swapFirst 0)).hom.naturality p) Y
  have h₄ := DiscValue.map_app_cast ((τ.value 3).map
    ((FundamentalGroupoid.map (DiscConfiguration.relabel (rotateThree 0)).precomp).map
      (T.map (S₂.map p)))) (DiscTuple.cons_rotateThree x y z Fin.elim0)
  have h₅ := DiscValue.map_app_cast ((τ.value 2).map (S₂.map p))
    (X' := Y ∘ swapFirst 0) (DiscTuple.cons_swapFirst (y ⊗ z) x Fin.elim0)
  have h₆ : ((τ.value 2).map p).app Y ≫ (τ.pairValueIso e₁ x (y ⊗ z)).hom =
      (τ.pairValueIso e₁ x (y ⊗ z)).hom ≫ τ.loopMap p x (y ⊗ z) := by
    rw [loopMap_eq, Iso.hom_inv_id_assoc]
  simp only [NatTrans.comp_app] at h₁ h₂ h₃
  simp only [shiftedValueIso, Iso.trans_hom, Category.assoc]
  exact chain_naturality h₄ h₁ h₂ h₅ h₃ h₆

theorem loopShift_hom (x y z : A) :
    ((τ.value 3).map (loopShift e₁)).app (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))) ≫
        (τ.shiftedValueIso x y z).hom =
      (τ.tripleValueIso e₁ x y z).hom ≫ (τ.oneDisc e₁).map (α_ x y z).hom := by
  have h := congrArg Iso.hom (τ.fuse_assoc e₁ x y z Fin.elim0)
  simp only [Iso.trans_hom] at h
  have h' := mapIso_consIso_cast (τ := τ) (e₁ := e₁) (α_ x y z)
    (merge_zero_eq_update (Fin.cons (x ⊗ y) (Fin.cons z Fin.elim0)))
    (merge_zero_eq_update (Fin.cons x (Fin.cons (y ⊗ z) Fin.elim0)))
  simp only [shiftedValueIso, tripleValueIso, pairValueIso, Iso.trans_hom]
  exact shift_chain h h' 

/-- A loop of the first of three discs is that of two discs with the others in one. -/
theorem tripleLoop_front {p : standard e₁ 2 ⟶ standard e₁ 2} {q : standard e₁ 3 ⟶ standard e₁ 3}
    (hq : IsFrontLoop p q) (x y z : A) :
    τ.tripleLoop q x y z = (τ.oneDisc e₁).map (α_ x y z).hom ≫ τ.loopMap p x (y ⊗ z) ≫
      (τ.oneDisc e₁).map (α_ x y z).inv := by
  let X : Fin 3 → A := Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))
  have h := congr_app (((τ.value 3).map_comp _ _).symm.trans
    ((congrArg (τ.value 3).map hq).trans ((τ.value 3).map_comp _ _))) X
  simp only [NatTrans.comp_app] at h
  have h₁ := shiftedValueIso_naturality (τ := τ) p x y z
  have h₂ := loopShift_hom (τ := τ) (e₁ := e₁) x y z
  rw [tripleLoop, Iso.inv_comp_eq]
  exact square_front h h₂ h₁ (Iso.hom_inv_id ((τ.oneDisc e₁).mapIso (α_ x y z)))

variable (τ) in
/-- The exchange of the labels of the first two of three standard discs. -/
def exchangeIso (x y z : A) :
    τ.value.obj ((DiscConfiguration.relabel (swapFirst 1)).precomp (standard e₁ 3).as)
        (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))) ≅
      τ.value.obj (standard e₁ 3).as (Fin.cons y (Fin.cons x (Fin.cons z Fin.elim0))) :=
  τ.value.cast rfl (DiscTuple.cons_swapFirst x y _) ≪≫
    DiscValue.relabelAt (τ.relabel (swapFirst 1)) _ _

theorem exchangeIso_naturality (q : standard e₁ 3 ⟶ standard e₁ 3) (x y z : A) :
    ((τ.value 3).map
        ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map q)).app
        (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))) ≫ (τ.exchangeIso x y z).hom =
      (τ.exchangeIso x y z).hom ≫ ((τ.value 3).map q).app _ := by
  let Y : Fin 3 → A := Fin.cons y (Fin.cons x (Fin.cons z Fin.elim0))
  have h₁ := congr_app ((τ.relabel (swapFirst 1)).hom.naturality q) Y
  have h₂ := DiscValue.map_app_cast ((τ.value 3).map
    ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map q))
    (X' := Y ∘ swapFirst 1) (DiscTuple.cons_swapFirst x y (Fin.cons z Fin.elim0))
  simp only [NatTrans.comp_app] at h₁
  simp only [exchangeIso, Iso.trans_hom, Category.assoc]
  exact ((reassoc_of% h₂) _).trans (congrArg (_ ≫ ·) h₁)

/-- A half turn is the braiding. -/
theorem loopTurn_hom (x y z : A) :
    ((τ.value 3).map (loopTurn e₁)).app (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))) ≫
        (τ.exchangeIso x y z).hom ≫ (τ.tripleValueIso e₁ y x z).hom =
      (τ.tripleValueIso e₁ x y z).hom ≫ (τ.oneDisc e₁).map ((β_ x y).hom ▷ z) := by
  have h := congrArg Iso.hom (τ.fuse_braiding (standard e₁ 2).as x y (Fin.cons z Fin.elim0))
  simp only [Iso.trans_hom] at h
  have h' := pairValueIso_naturality (τ := τ) (e₁ := e₁) (β_ x y) z
  exact turn_chain h h' 

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
private theorem eq_eqToHom_of_comp {P Q R : E} {hp : P = Q} {hr : P = R} (f : Q ⟶ R) (hq : Q = R)
    (h : eqToHom hp ≫ f = eqToHom hr) : f = eqToHom hq := by
  subst hp hr
  simpa using h

theorem relabelAt_one_eq {r : ℕ} {π : Equiv.Perm (Fin r)} (hπ : π = 1) (e : DiscEmbeddings o r)
    (X : Fin r → A) :
    DiscValue.relabelAt (τ.relabel π) e X = τ.value.cast
      (by rw [hπ]; exact DiscConfiguration.relabel_one_precomp e) (by rw [hπ]; rfl) := by
  subst hπ
  exact τ.relabel_one e X

/-- Renumbering twice by an involution is the identity. -/
theorem relabelAt_relabelAt {r : ℕ} {π : Equiv.Perm (Fin r)} (hπ : π * π = 1)
    (e : DiscEmbeddings o r) {X Y Z : Fin r → A} (hY : Z = Y ∘ π) (hX : Y = X ∘ π)
    (he : (DiscConfiguration.relabel π).precomp ((DiscConfiguration.relabel π).precomp e) = e)
    (hZ : Z = X) :
    (τ.value.cast rfl hY ≪≫ DiscValue.relabelAt (τ.relabel π) _ Y) ≪≫
        (τ.value.cast rfl hX ≪≫ DiscValue.relabelAt (τ.relabel π) e X) =
      τ.value.cast he hZ := by
  subst hY hX
  have h := (τ.relabel_mul π π e X).symm.trans (relabelAt_one_eq hπ e X)
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, DiscValue.cast, eqToIso.hom] at h'
  refine Iso.ext ?_
  simp only [Iso.trans_hom, DiscValue.cast, eqToIso.hom, eqToHom_refl, Category.id_comp]
  exact eq_eqToHom_of_comp _ _ h' 

/-- A half turn of exchanged discs is the braiding. -/
theorem loopTurnBack_hom (x y z : A) :
    ((τ.value 3).map (loopTurnBack e₁)).app (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))) ≫
        (τ.tripleValueIso e₁ x y z).hom =
      (τ.exchangeIso x y z).hom ≫ (τ.tripleValueIso e₁ y x z).hom ≫
        (τ.oneDisc e₁).map ((β_ y x).hom ▷ z) := by
  let W := (DiscConfiguration.relabel (swapFirst 1)).precomp (standard e₁ 3).as
  let Y : Fin 3 → A := Fin.cons y (Fin.cons x (Fin.cons z Fin.elim0))
  let X : Fin 3 → A := Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))
  have hY : X = Y ∘ swapFirst 1 := DiscTuple.cons_swapFirst x y (Fin.cons z Fin.elim0)
  have hX : Y = X ∘ swapFirst 1 := DiscTuple.cons_swapFirst y x (Fin.cons z Fin.elim0)
  have hs : (τ.value.cast rfl hY ≪≫ DiscValue.relabelAt (τ.relabel (swapFirst 1)) W Y).hom ≫
      (τ.exchangeIso y x z).hom =
        ((τ.value 3).map (eqToHom (congrArg FundamentalGroupoid.mk
          (relabel_swapFirst_twice (standard e₁ 3).as)))).app X := by
    refine Eq.trans (congrArg Iso.hom (relabelAt_relabelAt (τ := τ)
      (Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))) (standard e₁ 3).as hY hX
      (relabel_swapFirst_twice _) rfl)) ?_
    simp [DiscValue.cast, eqToHom_map]
  have h₁ := congr_app ((τ.relabel (swapFirst 1)).hom.naturality (loopTurn e₁)) Y
  have h₂ := DiscValue.map_app_cast ((τ.value 3).map
    ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map
        (loopTurn e₁))) hY
  have h₃ := loopTurn_hom (τ := τ) (e₁ := e₁) y x z
  simp only [NatTrans.comp_app] at h₁
  rw [loopTurnBack, Functor.map_comp, NatTrans.comp_app]
  exact (congrArg (fun t => (_ ≫ t) ≫ _) hs.symm).trans (back_chain h₂ h₁ h₃)

/-- A loop exchanged and conjugated by half turns is conjugated by the braiding. -/
theorem tripleLoop_beneath (q : standard e₁ 3 ⟶ standard e₁ 3) (x y z : A) :
    τ.tripleLoop (beneathLoop e₁ q) x y z =
      (τ.oneDisc e₁).map ((β_ y x).inv ▷ z) ≫ τ.tripleLoop q y x z ≫
        (τ.oneDisc e₁).map ((β_ y x).hom ▷ z) := by
  have h₁ := exchangeIso_naturality (τ := τ) q x y z
  have h₂ := loopTurnBack_hom (τ := τ) (e₁ := e₁) x y z
  let M := ((τ.value 3).mapIso (asIso (loopTurnBack e₁))).app
    (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0)))
  let b := (τ.oneDisc e₁).mapIso (whiskerRightIso (β_ y x) z)
  show (τ.tripleValueIso e₁ x y z).inv ≫ _ ≫ _ = _
  rw [Iso.inv_comp_eq]
  refine Eq.trans (congrArg (· ≫ _) ?_) (square_back M (τ.tripleValueIso e₁ y x z) b h₁ h₂)
  simp only [beneathLoop, Functor.map_comp, NatTrans.comp_app]
  rfl

/-- A loop conjugated by the two half turns. -/
theorem tripleLoop_turns (q : standard e₁ 3 ⟶ standard e₁ 3) (x y z : A) :
    τ.tripleLoop (loopTurn e₁ ≫
        (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map q ≫
          loopTurnBack e₁) x y z =
      (τ.oneDisc e₁).map ((β_ x y).hom ▷ z) ≫ τ.tripleLoop q y x z ≫
        (τ.oneDisc e₁).map ((β_ y x).hom ▷ z) := by
  rw [show τ.tripleLoop q y x z = (τ.tripleValueIso e₁ y x z).inv ≫
    ((τ.value 3).map q).app _ ≫ (τ.tripleValueIso e₁ y x z).hom from rfl]
  rw [tripleLoop, Iso.inv_comp_eq]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  exact turns_chain (loopTurn_hom (τ := τ) x y z) (exchangeIso_naturality (τ := τ) q x y z)
    (loopTurnBack_hom (τ := τ) x y z)

theorem tripleLoop_id (x y z : A) : τ.tripleLoop (𝟙 (standard e₁ 3)) x y z = 𝟙 _ := by
  simp [tripleLoop]

/-- The two half turns are the double braiding. -/
theorem tripleLoop_fullTurn (x y z : A) :
    τ.tripleLoop (loopTurn e₁ ≫ loopTurnBack e₁) x y z =
      (τ.oneDisc e₁).map ((β_ x y).hom ▷ z) ≫ (τ.oneDisc e₁).map ((β_ y x).hom ▷ z) := by
  have h := tripleLoop_turns (τ := τ) (𝟙 (standard e₁ 3)) x y z
  rwa [CategoryTheory.Functor.map_id, Category.id_comp, tripleLoop_id, Category.id_comp] at h

end Values

section Operations

attribute [local instance] ModuleActions.linearOpposite

variable {τ : DiscCocone k A (ModuleCat.{v} k)ᵒᵖ o} {N : A}
  (ψ : τ.oneDisc e₁ ≅ (linearYonedaOp k A).obj (op N))

/-- A map at one disc, as an operation on the maps into the object. -/
def mapOperation {X Y : A} (u : (τ.oneDisc e₁).obj X ⟶ (τ.oneDisc e₁).obj Y) :
    (Y ⟶ N) →ₗ[k] (X ⟶ N) :=
  (ψ.inv.app X ≫ u ≫ ψ.hom.app Y).unop.hom

theorem mapOperation_comp {X Y Z : A} (u : (τ.oneDisc e₁).obj X ⟶ (τ.oneDisc e₁).obj Y)
    (u' : (τ.oneDisc e₁).obj Y ⟶ (τ.oneDisc e₁).obj Z) (f : Z ⟶ N) :
    mapOperation ψ (u ≫ u') f = mapOperation ψ u (mapOperation ψ u' f) := by
  have h : ψ.inv.app X ≫ (u ≫ u') ≫ ψ.hom.app Z =
      (ψ.inv.app X ≫ u ≫ ψ.hom.app Y) ≫ ψ.inv.app Y ≫ u' ≫ ψ.hom.app Z := by simp
  rw [mapOperation, h]
  rfl

theorem mapOperation_map {X Y : A} (g : X ⟶ Y) (f : Y ⟶ N) :
    mapOperation ψ ((τ.oneDisc e₁).map g) f = g ≫ f := by
  have h : ψ.inv.app X ≫ (τ.oneDisc e₁).map g ≫ ψ.hom.app Y =
      ((linearYonedaOp k A).obj (op N)).map g := by
    rw [ψ.hom.naturality g, Iso.inv_hom_id_app_assoc]
  rw [mapOperation, h]
  rfl

theorem mapOperation_id (X : A) (f : X ⟶ N) : mapOperation ψ (𝟙 _) f = f := by
  rw [← CategoryTheory.Functor.map_id, mapOperation_map, Category.id_comp]

theorem mapOperation_loopMap (p : standard e₁ 2 ⟶ standard e₁ 2) (x y : A) :
    mapOperation ψ (τ.loopMap p x y) = loopOperation ψ p x y :=
  rfl

variable {p p' : standard e₁ 2 ⟶ standard e₁ 2} {q q' : standard e₁ 3 ⟶ standard e₁ 3}

theorem mapOperation_front (hq : IsFrontLoop p q) (x y z : A) (f : (x ⊗ y) ⊗ z ⟶ N) :
    mapOperation ψ (τ.tripleLoop q x y z) f =
      loopFront (fun x y => loopOperation ψ p x y) x y z f := by
  simp only [tripleLoop_front hq, mapOperation_comp, mapOperation_map, mapOperation_loopMap,
    loopFront]

theorem mapOperation_beneath (hq : IsFrontLoop p q) (x y z : A) (f : (x ⊗ y) ⊗ z ⟶ N) :
    mapOperation ψ (τ.tripleLoop (beneathLoop e₁ q) x y z) f =
      loopBeneath (fun x y => loopOperation ψ p x y) x y z f := by
  simp only [tripleLoop_beneath, mapOperation_comp, mapOperation_map, mapOperation_front ψ hq,
    loopBeneath]

/-- A loop which disappears when the first disc is forgotten gives the identity at the unit. -/
theorem loopOperation_unit
    (hp : (FundamentalGroupoid.map (DiscConfiguration.drop 1).precomp).map p = 𝟙 _)
    (y : A) (f : 𝟙_ A ⊗ y ⟶ N) : loopOperation ψ p (𝟙_ A) y f = f := by
  rw [← mapOperation_loopMap, loopMap_unit p hp, mapOperation_id]

/-- When two parallel discs go round as one after the other, the operation is multiplicative. -/
theorem loopOperation_tensor (hq : IsFrontLoop p q)
    (h : (FundamentalGroupoid.map (DiscConfiguration.pair 1).precomp).map p = beneathLoop e₁ q ≫ q)
    (x y z : A) (f : (x ⊗ y) ⊗ z ⟶ N) :
    loopOperation ψ p (x ⊗ y) z f =
      loopBeneath (fun x y => loopOperation ψ p x y) x y z
        (loopFront (fun x y => loopOperation ψ p x y) x y z f) := by
  rw [← mapOperation_loopMap, ← tripleLoop_pair, h, tripleLoop_comp, mapOperation_comp,
    mapOperation_beneath ψ hq, mapOperation_front ψ hq]

variable (hq : IsFrontLoop p q) (hq' : IsFrontLoop p' q')
include hq hq'

/-- Loops which commute when one passes beneath give operations which do. -/
theorem loopOperation_unlinked (h : q ≫ beneathLoop e₁ q' = beneathLoop e₁ q' ≫ q)
    (x y z : A) (f : (x ⊗ y) ⊗ z ⟶ N) :
    loopFront (fun x y => loopOperation ψ p x y) x y z
        (loopBeneath (fun x y => loopOperation ψ p' x y) x y z f) =
      loopBeneath (fun x y => loopOperation ψ p' x y) x y z
        (loopFront (fun x y => loopOperation ψ p x y) x y z f) := by
  rw [← mapOperation_front ψ hq, ← mapOperation_beneath ψ hq', ← mapOperation_beneath ψ hq',
    ← mapOperation_front ψ hq, ← mapOperation_comp, ← mapOperation_comp, ← tripleLoop_comp,
    ← tripleLoop_comp, h]

/-- The nested relation of loops gives that of the operations. -/
theorem loopOperation_nested
    (h : q ≫ loopTurn e₁ ≫
        (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map q' =
      beneathLoop e₁ q' ≫ q ≫ loopTurn e₁)
    (x y z : A) (f : (y ⊗ x) ⊗ z ⟶ N) :
    loopFront (fun x y => loopOperation ψ p x y) x y z ((β_ x y).hom ▷ z ≫
        loopFront (fun x y => loopOperation ψ p' x y) y x z f) =
      loopBeneath (fun x y => loopOperation ψ p' x y) x y z
        (loopFront (fun x y => loopOperation ψ p x y) x y z ((β_ x y).hom ▷ z ≫ f)) := by
  have h₁ := congrArg (fun u => τ.tripleLoop (u ≫ loopTurnBack e₁) x y z) h
  simp only [Category.assoc, tripleLoop_comp _ _ x y z] at h₁
  rw [tripleLoop_turns, tripleLoop_fullTurn] at h₁
  have h₂ : τ.tripleLoop q x y z ≫ (τ.oneDisc e₁).map ((β_ x y).hom ▷ z) ≫
      τ.tripleLoop q' y x z = τ.tripleLoop (beneathLoop e₁ q') x y z ≫
        τ.tripleLoop q x y z ≫ (τ.oneDisc e₁).map ((β_ x y).hom ▷ z) := by
    rw [← cancel_mono ((τ.oneDisc e₁).map ((β_ y x).hom ▷ z))]
    simpa only [Category.assoc] using h₁
  rw [← mapOperation_map ψ, ← mapOperation_map ψ ((β_ x y).hom ▷ z) f,
    ← mapOperation_front ψ hq', ← mapOperation_front ψ hq, ← mapOperation_front ψ hq,
    ← mapOperation_beneath ψ hq', ← mapOperation_comp, ← mapOperation_comp, ← mapOperation_comp,
    ← mapOperation_comp]
  simp only [Category.assoc, h₂]

/-- The linked relation of loops gives that of the operations. -/
theorem loopOperation_linked
    (h : q ≫ loopTurn e₁ ≫
        (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map q' ≫
          loopTurnBack e₁ = beneathLoop e₁ q' ≫ q)
    (x y z : A) (f : (x ⊗ y) ⊗ z ⟶ N) :
    loopFront (fun x y => loopOperation ψ p x y) x y z ((β_ x y).hom ▷ z ≫
        loopFront (fun x y => loopOperation ψ p' x y) y x z ((β_ y x).hom ▷ z ≫ f)) =
      loopBeneath (fun x y => loopOperation ψ p' x y) x y z
        (loopFront (fun x y => loopOperation ψ p x y) x y z f) := by
  have h₁ := congrArg (fun u => τ.tripleLoop u x y z) h
  simp only [tripleLoop_comp _ _ x y z] at h₁
  rw [tripleLoop_turns] at h₁
  rw [← mapOperation_map ψ, ← mapOperation_map ψ ((β_ y x).hom ▷ z) f,
    ← mapOperation_front ψ hq', ← mapOperation_front ψ hq, ← mapOperation_front ψ hq,
    ← mapOperation_beneath ψ hq', ← mapOperation_comp, ← mapOperation_comp, ← mapOperation_comp,
    ← mapOperation_comp]
  simp only [Category.assoc, h₁]

end Operations

end Canon.DiscCocone
