import Canon.Other.Proofs.FactorizationHomology.Balanced

/-!
# Laws carried along morphisms of operations

Values at embedded discs with renumbering, splitting and forgetting, but without laws, and their
morphisms. A morphism turns a side of a law into the same side, for all changes of the objects in
the discs. So the laws hold where the morphisms into such operations from cocones are jointly
epimorphic. Where the morphisms from them into cocones are jointly monomorphic on endomorphisms of
the values at one or more discs, all laws hold whose source has a disc, and the two remaining laws
are asked at no discs.

## Main definitions

* `Canon.DiscCocone.Operations` and their morphisms `Canon.DiscCocone.Operations.Hom`;
* `Canon.DiscCocone.ofJointlyEpi`, `Canon.DiscCocone.ofJointlyMonic`: cocones made by morphisms.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.DiscCocone

universe w v u vE uE uM t

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}

variable (A E o) in
/-- Values at all families of discs with renumbering, splitting and forgetting, no laws asked. -/
structure Operations where
  /-- The values. -/
  value : DiscValue A E o
  /-- The discs renumbered. -/
  relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)),
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ value r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ) ≅ value r
  /-- Two discs in the first one take the tensor product. -/
  fuse : ∀ r, FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ value (r + 2) ≅
    value (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r)
  /-- An empty first disc takes the unit. -/
  unit : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ value r ≅
    value (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r)

/-- The operations of a cocone. -/
abbrev operations (σ : DiscCocone k A E o) : Operations A E o where
  value := σ.value
  relabel := σ.relabel
  fuse := σ.fuse
  unit := σ.unit

namespace Operations

/-- A morphism of operations. -/
@[ext]
structure Hom (V W : Operations A E o) where
  /-- The transformations of the values. -/
  app : ∀ r, V.value r ⟶ W.value r
  relabel_comm : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)), (V.relabel τ).hom ≫ app r =
    Functor.whiskerLeft (FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp)
      (Functor.whiskerRight (app r)
        ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ))) ≫ (W.relabel τ).hom
  fuse_comm : ∀ r, (V.fuse r).hom ≫ Functor.whiskerRight (app (r + 1))
      ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r)) =
    Functor.whiskerLeft (FundamentalGroupoid.map (DiscConfiguration.pair r).precomp)
      (app (r + 2)) ≫ (W.fuse r).hom
  unit_comm : ∀ r, (V.unit r).hom ≫ Functor.whiskerRight (app (r + 1))
      ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r)) =
    Functor.whiskerLeft (FundamentalGroupoid.map (DiscConfiguration.drop r).precomp)
      (app r) ≫ (W.unit r).hom

/-- The identity morphism. -/
@[simps]
def Hom.id (V : Operations A E o) : V.Hom V where
  app _ := 𝟙 _
  relabel_comm τ := by simp
  fuse_comm r := by simp
  unit_comm r := by simp

variable {V W : Operations A E o} (f : V.Hom W)

/-- A morphism after a change of the objects in the discs. -/
def Hom.along {r : ℕ} (e : DiscEmbeddings o r) {Y X : Fin r → A} (g : Y ⟶ X) :
    V.value.obj e Y ⟶ W.value.obj e X :=
  ((V.value r).obj ⟨e⟩).map g ≫ ((f.app r).app ⟨e⟩).app X

/-- Two isomorphisms make a square with a morphism after changes of the objects at their ends. -/
def Hom.Commutes {r s : ℕ} {e : DiscEmbeddings o r} {e' : DiscEmbeddings o s} {Y X : Fin r → A}
    {Y' X' : Fin s → A} (g : Y ⟶ X) (g' : Y' ⟶ X') (a : V.value.obj e Y ≅ V.value.obj e' Y')
    (b : W.value.obj e X ≅ W.value.obj e' X') : Prop :=
  f.along e g ≫ b.hom = a.hom ≫ f.along e' g'

namespace Hom.Commutes

variable {f} {r s t : ℕ} {e : DiscEmbeddings o r} {e' : DiscEmbeddings o s}
  {e'' : DiscEmbeddings o t} {Y X : Fin r → A} {Y' X' : Fin s → A} {Y'' X'' : Fin t → A}

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- A square after no change of the objects at the source. -/
theorem id_source {g' : Y' ⟶ X'} {a : V.value.obj e X ≅ V.value.obj e' Y'}
    {b : W.value.obj e X ≅ W.value.obj e' X'} (h : f.Commutes (𝟙 X) g' a b) :
    ((f.app r).app ⟨e⟩).app X ≫ b.hom = a.hom ≫ f.along e' g' :=
  Eq.trans (congrArg (· ≫ _) ((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _).symm))) h

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Squares compose. -/
theorem trans {g : Y ⟶ X} {g' : Y' ⟶ X'} {g'' : Y'' ⟶ X''}
    {a : V.value.obj e Y ≅ V.value.obj e' Y'} {b : W.value.obj e X ≅ W.value.obj e' X'}
    {a' : V.value.obj e' Y' ≅ V.value.obj e'' Y''} {b' : W.value.obj e' X' ≅ W.value.obj e'' X''}
    (h : f.Commutes g g' a b) (h' : f.Commutes g' g'' a' b') :
    f.Commutes g g'' (a ≪≫ a') (b ≪≫ b') := by
  unfold Hom.Commutes at *
  rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% h, h', Category.assoc]

end Hom.Commutes

/-- A change of renumbered objects, on the objects as they were numbered. -/
def unrelabel {r : ℕ} {τ : Equiv.Perm (Fin r)} {Y X : Fin r → A} (g : Y ∘ τ ⟶ X ∘ τ) : Y ⟶ X :=
  fun i => cast (congrArg₂ (· ⟶ ·) (congrArg Y (τ.apply_symm_apply i))
    (congrArg X (τ.apply_symm_apply i))) (g (τ.symm i))

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem relabel_map_unrelabel {r : ℕ} {τ : Equiv.Perm (Fin r)} {Y X : Fin r → A}
    (g : Y ∘ τ ⟶ X ∘ τ) : (DiscTuple.relabel A τ).map (unrelabel g) = g := by
  funext i
  have key : ∀ j (h : j = i), cast (congrArg₂ (· ⟶ ·) (congrArg (fun j => Y (τ j)) h)
      (congrArg (fun j => X (τ j)) h)) (g j) = g i := by
    rintro j rfl; rfl
  exact key _ (τ.symm_apply_apply i)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem unrelabel_eq {r : ℕ} {τ : Equiv.Perm (Fin r)} {Y X : Fin r → A} {g : Y ∘ τ ⟶ X ∘ τ}
    (h : Y ⟶ X) (hg : (DiscTuple.relabel A τ).map h = g) : unrelabel g = h := by
  subst hg
  funext i
  have key : ∀ j (e : j = i), cast (congrArg₂ (· ⟶ ·) (congrArg Y e) (congrArg X e)) (h j) = h i :=
    by rintro j rfl; rfl
  exact key _ (τ.apply_symm_apply i)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem unrelabel_mul {r : ℕ} {τ τ' : Equiv.Perm (Fin r)} {Y X : Fin r → A}
    (g : Y ∘ ⇑(τ * τ') ⟶ X ∘ ⇑(τ * τ')) :
    unrelabel g = unrelabel (τ := τ) (unrelabel (τ := τ') g) :=
  unrelabel_eq _ ((congrArg (DiscTuple.relabel A τ').map (relabel_map_unrelabel (τ := τ) _)).trans
    (relabel_map_unrelabel (τ := τ') (Y := Y ∘ τ) (X := X ∘ τ) g))

variable {r : ℕ}

omit [Preadditive E] in
/-- A naturality square followed by a square of a morphism. -/
theorem paste {P Q R S S' T : E} {g : P ⟶ Q} {p : Q ⟶ R} {b : R ⟶ T} {a : P ⟶ S} {g' : S ⟶ S'}
    {p' : S' ⟶ T} {a' : Q ⟶ S'} (hn : g ≫ a' = a ≫ g') (hc : a' ≫ p' = p ≫ b) :
    (g ≫ p) ≫ b = a ≫ g' ≫ p' := by
  rw [Category.assoc, ← hc, reassoc_of% hn]

omit [Preadditive E] in
omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Squares of renumbering. -/
theorem commutes_relabelAt (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) {Y X : Fin r → A}
    (g : Y ∘ τ ⟶ X ∘ τ) :
    f.Commutes g (unrelabel g) (DiscValue.relabelAt (V.relabel τ) e Y)
      (DiscValue.relabelAt (W.relabel τ) e X) := by
  have hn := ((V.relabel τ).hom.app ⟨e⟩).naturality (unrelabel g)
  refine paste (Eq.trans ?_ hn) (congrArg (fun η => (η.app ⟨e⟩).app X) (f.relabel_comm τ))
  exact congrArg (fun h => ((V.value r).obj _).map h ≫ _) (relabel_map_unrelabel g).symm

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Squares of splitting. -/
theorem commutes_fuseAt (e : DiscEmbeddings o (r + 1)) {Y X : Fin (r + 2) → A} (g : Y ⟶ X) :
    f.Commutes g ((DiscTuple.merge A r).map g) (DiscValue.fuseAt V.fuse e Y)
      (DiscValue.fuseAt W.fuse e X) := by
  exact paste (((V.fuse r).hom.app ⟨e⟩).naturality g)
    (congrArg (fun η => (η.app ⟨e⟩).app X) (f.fuse_comm r))

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Squares of forgetting. -/
theorem commutes_unitAt (e : DiscEmbeddings o (r + 1)) {Y X : Fin r → A} (g : Y ⟶ X) :
    f.Commutes g ((DiscTuple.addUnit A r).map g) (DiscValue.unitAt V.unit e Y)
      (DiscValue.unitAt W.unit e X) := by
  exact paste (((V.unit r).hom.app ⟨e⟩).naturality g)
    (congrArg (fun η => (η.app ⟨e⟩).app X) (f.unit_comm r))

/-- A change of objects, read on equal objects. -/
def recast {Y X Y' X' : Fin r → A} (g : Y ⟶ X) (hY : Y = Y') (hX : X = X') : Y' ⟶ X' :=
  fun i => cast (congrArg₂ (· ⟶ ·) (congrFun hY i) (congrFun hX i)) (g i)

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Squares of equalities. -/
theorem commutes_cast {e e' : DiscEmbeddings o r} {Y X Y' X' : Fin r → A} (g : Y ⟶ X) (he : e = e')
    (hY : Y = Y') (hX : X = X') :
    f.Commutes g (recast g hY hX) (V.value.cast he hY) (W.value.cast he hX) := by
  subst he hY hX
  have : recast g rfl rfl = g := rfl
  simp [Hom.Commutes, DiscValue.cast, this]

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Squares of isomorphic objects. -/
theorem commutes_mapIso (e : DiscEmbeddings o r) {Y X Y' X' : Fin r → A} (g : Y ⟶ X) (φ : Y ≅ Y')
    (ψ : X ≅ X') :
    f.Commutes g (φ.inv ≫ g ≫ ψ.hom) (V.value.mapIso e φ) (W.value.mapIso e ψ) := by
  refine paste (a' := ((V.value r).obj ⟨e⟩).map ψ.hom) ?_ (((f.app r).app ⟨e⟩).naturality ψ.hom)
  refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp _ _ _))
  exact congrArg _ (φ.hom_inv_id_assoc _).symm

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Squares of motions. -/
theorem commutes_transportMotion {s : ℕ} (m : DiscMotion s r) (e : DiscEmbeddings o r)
    {x y : DiscEmbeddings o s} (hx : (m.config 0).precomp e = x) (hy : (m.config 1).precomp e = y)
    {Y X : Fin s → A} (g : Y ⟶ X) :
    f.Commutes g g (V.value.transportMotion m e hx hy Y) (W.value.transportMotion m e hx hy X) := by
  exact paste
    (((V.value s).map (Path.Homotopic.Quotient.mk (m.path e hx hy) :
      FundamentalGroupoid.mk x ⟶ ⟨y⟩)).naturality g)
    (congrArg (fun η => η.app X) ((f.app s).naturality
      (Path.Homotopic.Quotient.mk (m.path e hx hy) : FundamentalGroupoid.mk x ⟶ ⟨y⟩)))

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- A law that holds at the source holds where the morphisms out of the sources are jointly
epimorphic. -/
theorem eq_of_jointlyEpi {ι : Type t} {s : ι → Operations A E o} (f : ∀ j, (s j).Hom W) {n m : ℕ}
    {e : DiscEmbeddings o n} {e' : DiscEmbeddings o m} {X : Fin n → A} {X' : Fin m → A}
    {a b : W.value.obj e X ≅ W.value.obj e' X'}
    (H : ∀ r (e : DiscEmbeddings o r) (X : Fin r → A) (Z : E) (u u' : W.value.obj e X ⟶ Z),
      (∀ j, (((f j).app r).app ⟨e⟩).app X ≫ u = (((f j).app r).app ⟨e⟩).app X ≫ u') → u = u')
    (h : ∀ j, ∃ (gL gR : X' ⟶ X') (a' b' : (s j).value.obj e X ≅ (s j).value.obj e' X'),
      a' = b' ∧ (f j).Commutes (𝟙 X) gL a' a ∧ (f j).Commutes (𝟙 X) gR b' b ∧ gL = gR) :
    a = b := by
  refine Iso.ext (H _ _ _ _ _ _ fun j => ?_)
  obtain ⟨gL, _, a', b', rfl, ha, hb, rfl⟩ := h j
  exact ha.id_source.trans hb.id_source.symm

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- A law that holds at the target holds where the morphisms into the targets are jointly
monomorphic on endomorphisms of the values, both sides being natural in the objects. -/
theorem eq_of_jointlyMonic {ι : Type t} {s : ι → Operations A E o} (f : ∀ j, W.Hom (s j))
    {n m : ℕ} {e : DiscEmbeddings o n} {e' : DiscEmbeddings o m} {P : Type*} {src : P → Fin n → A}
    {tgt : P → Fin m → A} {a b : ∀ p, W.value.obj e (src p) ≅ W.value.obj e' (tgt p)}
    (H : ∀ u : (W.value n).obj ⟨e⟩ ⟶ (W.value n).obj ⟨e⟩,
      (∀ j, u ≫ ((f j).app n).app ⟨e⟩ = ((f j).app n).app ⟨e⟩) → u = 𝟙 _)
    (param : (Fin n → A) → P) (hsrc : ∀ X, src (param X) = X)
    (hnat : ∀ p q (g : src p ⟶ src q), ∃ gL gR, (Hom.id W).Commutes g gL (a p) (a q) ∧
      (Hom.id W).Commutes g gR (b p) (b q) ∧ gL = gR)
    (hlaw : ∀ j p, ∃ (gL gR : tgt p ⟶ tgt p)
      (a' b' : (s j).value.obj e (src p) ≅ (s j).value.obj e' (tgt p)),
      a' = b' ∧ (f j).Commutes (𝟙 (src p)) gL (a p) a' ∧
        (f j).Commutes (𝟙 (src p)) gR (b p) b' ∧ gL = gR) :
    ∀ p, a p = b p := by
  let δ : ∀ p, W.value.obj e (src p) ⟶ W.value.obj e (src p) := fun p => (a p).hom ≫ (b p).inv
  have hδ : ∀ p q (g : src p ⟶ src q),
      ((W.value n).obj ⟨e⟩).map g ≫ δ q = δ p ≫ ((W.value n).obj ⟨e⟩).map g := fun p q g => by
    obtain ⟨g', _, ha, hb, rfl⟩ := hnat p q g
    simp only [Hom.Commutes, Hom.along, Hom.id_app, NatTrans.id_app, Category.comp_id] at ha hb
    simp only [δ, reassoc_of% ha, Category.assoc]
    exact congrArg _ ((Iso.comp_inv_eq _).2 (by rw [Category.assoc, hb, Iso.inv_hom_id_assoc]))
  have hf : ∀ j p, δ p ≫ (((f j).app n).app ⟨e⟩).app (src p) =
      (((f j).app n).app ⟨e⟩).app (src p) := fun j p => by
    obtain ⟨g', _, a', b', rfl, ha, hb, rfl⟩ := hlaw j p
    have ha' := ha.id_source
    have hb' := hb.id_source
    rw [← cancel_mono a'.hom, Category.assoc]
    refine Eq.trans ?_ ha'.symm
    simp only [δ, Category.assoc]
    rw [hb', Iso.inv_hom_id_assoc]
  let u : (W.value n).obj ⟨e⟩ ⟶ (W.value n).obj ⟨e⟩ :=
    { app := fun X => eqToHom (congrArg _ (hsrc X).symm) ≫ δ (param X) ≫
        eqToHom (congrArg _ (hsrc X))
      naturality := fun X Y g => by
        have h := hδ (param X) (param Y) (eqToHom (hsrc X) ≫ g ≫ eqToHom (hsrc Y).symm)
        simp only [Functor.map_comp, eqToHom_map, Category.assoc] at h
        rw [← cancel_epi (eqToHom (congrArg ((W.value n).obj ⟨e⟩).obj (hsrc X)))]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
        rw [← cancel_mono (eqToHom (congrArg ((W.value n).obj ⟨e⟩).obj (hsrc Y).symm))]
        simpa using h }
  have hu : u = 𝟙 _ := H u fun j => by
    ext X
    have key : ∀ p Y (hY : src p = Y), (eqToHom (congrArg ((W.value n).obj ⟨e⟩).obj hY.symm) ≫
        δ p ≫ eqToHom (congrArg ((W.value n).obj ⟨e⟩).obj hY)) ≫ (((f j).app n).app ⟨e⟩).app Y =
          (((f j).app n).app ⟨e⟩).app Y := by
      rintro p Y rfl
      simpa using hf j p
    exact key _ _ (hsrc X)
  intro p
  have h1 : δ (param (src p)) = 𝟙 _ := by
    have := congrArg (fun η => η.app (src p)) hu
    simp only [u, NatTrans.id_app] at this
    rw [← cancel_epi (eqToHom (congrArg _ (hsrc (src p)).symm)),
      ← cancel_mono (eqToHom (congrArg _ (hsrc (src p))))]
    simpa using this
  have h2 := hδ (param (src p)) p (eqToHom (hsrc _))
  rw [h1, Category.id_comp] at h2
  have h3 : δ p = 𝟙 _ := (cancel_epi _).1 (h2.trans (Category.comp_id _).symm)
  exact Iso.ext (((Iso.comp_inv_eq _).1 h3).trans (Category.id_comp _))

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Both sides of a law at one end of a morphism give squares with equal changes of the objects. -/
theorem exists_squares {n m : ℕ} {e : DiscEmbeddings o n} {e' : DiscEmbeddings o m}
    {Y X : Fin n → A} {Y' X' : Fin m → A} {g : Y ⟶ X} {gL gR : Y' ⟶ X'}
    {a' b' : V.value.obj e Y ≅ V.value.obj e' Y'} {a b : W.value.obj e X ≅ W.value.obj e' X'}
    (law : a' = b') (ha : f.Commutes g gL a' a) (hb : f.Commutes g gR b' b) (hg : gL = gR) :
    ∃ (gL gR : Y' ⟶ X') (a' b' : V.value.obj e Y ≅ V.value.obj e' Y'),
      a' = b' ∧ f.Commutes g gL a' a ∧ f.Commutes g gR b' b ∧ gL = gR :=
  ⟨gL, gR, a', b', law, ha, hb, hg⟩

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem conj_associator {a b c a' b' c' : A} (p : a ⟶ a') (q : b ⟶ b') (s : c ⟶ c') :
    (α_ a b c).inv ≫ ((p ⊗ₘ q) ⊗ₘ s) ≫ (α_ a' b' c').hom = p ⊗ₘ (q ⊗ₘ s) := by
  rw [associator_naturality, Iso.inv_hom_id_assoc]

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem conj_leftUnitor {a a' : A} (p : a ⟶ a') :
    (λ_ a).inv ≫ (𝟙 (𝟙_ A) ⊗ₘ p) ≫ (λ_ a').hom = p := by
  simp

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem conj_rightUnitor {a a' : A} (p : a ⟶ a') :
    (ρ_ a).inv ≫ (p ⊗ₘ 𝟙 (𝟙_ A)) ≫ (ρ_ a').hom = p := by
  simp

omit [BalancedBraided A] [Preadditive A] in
theorem conj_braiding {a b a' b' : A} (p : a ⟶ a') (q : b ⟶ b') :
    (β_ a b).inv ≫ (p ⊗ₘ q) ≫ (β_ a' b').hom = q ⊗ₘ p := by
  rw [BraidedCategory.braiding_naturality, Iso.inv_hom_id_assoc]

omit [Preadditive A] in
theorem conj_twist {a a' : A} (p : a ⟶ a') :
    p = (BalancedBraided.twist a).inv ≫ p ≫ (BalancedBraided.twist a').hom := by
  rw [BalancedBraided.twist_naturality, Iso.inv_hom_id_assoc]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem conj_id {a a' : A} (p : a ⟶ a') : 𝟙 a ≫ p ≫ 𝟙 a' = p := by
  simp

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Both sides of a law at one end, for a change at their source. -/
theorem exists_natural {n m : ℕ} {e : DiscEmbeddings o n} {e' : DiscEmbeddings o m}
    {Y X : Fin n → A} {Y' X' : Fin m → A} {g : Y ⟶ X} {gL gR : Y' ⟶ X'}
    {a b : V.value.obj e Y ≅ V.value.obj e' Y'} {a' b' : W.value.obj e X ≅ W.value.obj e' X'}
    (ha : f.Commutes g gL a a') (hb : f.Commutes g gR b b') (hg : gL = gR) :
    ∃ gL gR : Y' ⟶ X', f.Commutes g gL a a' ∧ f.Commutes g gR b b' ∧ gL = gR :=
  ⟨gL, gR, ha, hb, hg⟩

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Both sides of a law at the target of a morphism. -/
theorem exists_targets {n m : ℕ} {e : DiscEmbeddings o n} {e' : DiscEmbeddings o m}
    {Y X : Fin n → A} {Y' X' : Fin m → A} {g : Y ⟶ X} {gL gR : Y' ⟶ X'}
    {a b : V.value.obj e Y ≅ V.value.obj e' Y'} {a' b' : W.value.obj e X ≅ W.value.obj e' X'}
    (law : a' = b') (ha : f.Commutes g gL a a') (hb : f.Commutes g gR b b') (hg : gL = gR) :
    ∃ (gL gR : Y' ⟶ X') (a' b' : W.value.obj e X ≅ W.value.obj e' X'),
      a' = b' ∧ f.Commutes g gL a a' ∧ f.Commutes g gR b b' ∧ gL = gR :=
  ⟨gL, gR, a', b', law, ha, hb, hg⟩

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Equalities compose. -/
theorem cast_trans {e e' e'' : DiscEmbeddings o r} {X X' X'' : Fin r → A} (he : e = e')
    (hX : X = X') (he' : e' = e'') (hX' : X' = X'') :
    W.value.cast he hX ≪≫ W.value.cast he' hX' = W.value.cast (he.trans he') (hX.trans hX') := by
  subst he hX he' hX'
  ext
  simp [DiscValue.cast]

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- Renumbering by a permutation equal to the identity. -/
theorem relabelAt_eq {σ : Equiv.Perm (Fin r)} (hσ : σ = 1) {e : DiscEmbeddings o r}
    {X : Fin r → A} (h : DiscValue.relabelAt (W.relabel 1) e X =
      W.value.cast (DiscConfiguration.relabel_one_precomp e) rfl) :
    DiscValue.relabelAt (W.relabel σ) e X =
      W.value.cast (hσ ▸ DiscConfiguration.relabel_one_precomp e) (hσ ▸ rfl) := by
  subst hσ
  exact h

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- A change of discs and objects by equalities passes forgetting. -/
theorem unitAt_eq {e e' : DiscEmbeddings o (r + 1)} {X X' : Fin r → A} (he : e' = e)
    (hX : X' = X) :
    DiscValue.unitAt W.unit e' X' = W.value.cast (by rw [he]) hX ≪≫
      DiscValue.unitAt W.unit e X ≪≫ W.value.cast he.symm (by rw [hX]) := by
  subst he hX
  ext
  simp [DiscValue.cast]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Category.{v} A] in
/-- A property of pairs in curried form, to be used backwards. -/
theorem forall_uncurry {α : Type*} {β : Type*} {Q : α → β → Prop}
    (h : ∀ p : α × β, Q p.1 p.2) : ∀ a b, Q a b :=
  fun a b => h (a, b)

end Operations

section Constructors

open Operations

variable (W : Operations A E o) {ι : Type t} (s : ι → DiscCocone k A E o)
  (hc : ∀ {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) (i : Fin r),
    PreservesColimitsOfSize.{v, v} (DiscTuple.update X i ⋙ (W.value r).obj ⟨e⟩))
  (ha : ∀ {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) (i : Fin r),
    (DiscTuple.update X i ⋙ (W.value r).obj ⟨e⟩).Additive)
  (hl : ∀ {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) (i : Fin r),
    haveI := ha e X i
    (DiscTuple.update X i ⋙ (W.value r).obj ⟨e⟩).Linear k)

-- twelve laws are checked step by step in one definition
set_option maxHeartbeats 1200000 in
/-- Operations into which morphisms from cocones are jointly epimorphic form a cocone. -/
def ofJointlyEpi (f : ∀ j, (s j).operations.Hom W)
    (H : ∀ r (e : DiscEmbeddings o r) (X : Fin r → A) (Z : E) (u u' : W.value.obj e X ⟶ Z),
      (∀ j, (((f j).app r).app ⟨e⟩).app X ≫ u = (((f j).app r).app ⟨e⟩).app X ≫ u') → u = u') :
    DiscCocone k A E o := by
  refine
  { value := W.value
    relabel := W.relabel
    fuse := W.fuse
    unit := W.unit
    preservesColimits := hc
    additive := ha
    linear := hl
    relabel_one := fun e X => eq_of_jointlyEpi f H fun j => ?relabel_one
    relabel_mul := fun τ τ' e X => eq_of_jointlyEpi f H fun j => ?relabel_mul
    fuse_relabel := fun τ e X => eq_of_jointlyEpi f H fun j => ?fuse_relabel
    unit_relabel := fun τ e X => eq_of_jointlyEpi f H fun j => ?unit_relabel
    fuse_fuse := fun e a b c d T => eq_of_jointlyEpi f H fun j => ?fuse_fuse
    unit_unit := fun e T => eq_of_jointlyEpi f H fun j => ?unit_unit
    fuse_unit := fun e a b T => eq_of_jointlyEpi f H fun j => ?fuse_unit
    fuse_assoc := fun e a b c T => eq_of_jointlyEpi f H fun j => ?fuse_assoc
    fuse_unit_left := fun e a T => eq_of_jointlyEpi f H fun j => ?fuse_unit_left
    fuse_unit_right := fun e a T => eq_of_jointlyEpi f H fun j => ?fuse_unit_right
    fuse_braiding := fun e a b T => eq_of_jointlyEpi f H fun j => ?fuse_braiding
    turn_twist := fun e a T => eq_of_jointlyEpi f H fun j => ?turn_twist }
  case' relabel_one => apply exists_squares _ ((s j).relabel_one e X)
  case' relabel_mul => apply exists_squares _ ((s j).relabel_mul τ τ' e X)
  case' fuse_relabel => apply exists_squares _ ((s j).fuse_relabel τ e X)
  case' unit_relabel => apply exists_squares _ ((s j).unit_relabel τ e X)
  case' fuse_fuse => apply exists_squares _ ((s j).fuse_fuse e a b c d T)
  case' unit_unit => apply exists_squares _ ((s j).unit_unit e T)
  case' fuse_unit => apply exists_squares _ ((s j).fuse_unit e a b T)
  case' fuse_assoc => apply exists_squares _ ((s j).fuse_assoc e a b c T)
  case' fuse_unit_left => apply exists_squares _ ((s j).fuse_unit_left e a T)
  case' fuse_unit_right => apply exists_squares _ ((s j).fuse_unit_right e a T)
  case' fuse_braiding => apply exists_squares _ ((s j).fuse_braiding e a b T)
  case' turn_twist => apply exists_squares _ ((s j).turn_twist e a T)
  all_goals repeat' first
    | apply Hom.Commutes.trans
    | exact commutes_relabelAt _ _ _ _
    | exact commutes_fuseAt _ _ _
    | exact commutes_unitAt _ _ _
    | exact commutes_mapIso _ _ _ _ _
    | exact commutes_transportMotion _ _ _ _ _ _
    | exact commutes_cast _ _ _ _ _
    | exact unrelabel_mul _
    | exact funext fun _ => rfl
    | exact funext (Fin.cases rfl fun _ => rfl)
    | exact funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
    | exact funext (Fin.cases (conj_associator _ _ _) fun _ => conj_id _)
    | exact funext (Fin.cases (conj_leftUnitor _) fun _ => conj_id _)
    | exact funext (Fin.cases (conj_rightUnitor _) fun _ => conj_id _)
    | exact funext (Fin.cases (conj_braiding _ _) fun _ => conj_id _)
    | exact funext (Fin.cases (conj_twist _) fun _ => (conj_id _).symm)

variable (f : ∀ j, W.Hom (s j).operations)
  (H : ∀ r (e : DiscEmbeddings o (r + 1))
    (u : (W.value (r + 1)).obj ⟨e⟩ ⟶ (W.value (r + 1)).obj ⟨e⟩),
    (∀ j, u ≫ ((f j).app (r + 1)).app ⟨e⟩ = ((f j).app (r + 1)).app ⟨e⟩) → u = 𝟙 _)

include H in
/-- Renumbering by the identity, for at least one disc. -/
theorem relabel_one_of_jointlyMonic {r : ℕ} (e : DiscEmbeddings o (r + 1)) :
    ∀ X : Fin (r + 1) → A, DiscValue.relabelAt (W.relabel 1) e X =
      W.value.cast (DiscConfiguration.relabel_one_precomp e) rfl := by
  refine eq_of_jointlyMonic f (H _ _) id (fun _ => rfl) (fun p q g => ?natural) fun j p => ?target
  case' natural => apply exists_natural
  case' target => apply exists_targets _ ((s j).relabel_one e p)
  all_goals first
    | exact commutes_relabelAt _ _ _ _
    | exact commutes_cast _ _ _ _ _
    | exact funext fun _ => rfl

include H in
/-- The unit of the tensor product on the left. -/
theorem fuse_unit_left_of_jointlyMonic {r : ℕ} (e : DiscEmbeddings o (r + 1)) :
    ∀ (a : A) (T : Fin r → A), DiscValue.unitAt W.unit _ (Fin.cons a T) ≪≫
      DiscValue.fuseAt W.fuse e (Fin.cons (𝟙_ A) (Fin.cons a T)) ≪≫
      W.value.mapIso e (DiscTuple.consIso (λ_ a) T) =
    W.value.transportMotion (DiscMotion.grow r 1 norm_one) e
      (DiscMotion.grow_one_zero e) (DiscMotion.grow_one 1 norm_one e) _ := by
  refine forall_uncurry <| eq_of_jointlyMonic f (H _ _) (fun X => (X 0, Fin.tail X))
    (fun X => Fin.cons_self_tail X) (fun p q g => ?natural) fun j p => ?target
  case' natural => apply exists_natural
  case' target => apply exists_targets _ ((s j).fuse_unit_left e p.1 p.2)
  all_goals repeat' first
    | apply Hom.Commutes.trans
    | exact commutes_unitAt _ _ _
    | exact commutes_fuseAt _ _ _
    | exact commutes_mapIso _ _ _ _ _
    | exact commutes_transportMotion _ _ _ _ _ _
    | exact funext (Fin.cases (conj_leftUnitor _) fun _ => conj_id _)

include H in
/-- The unit of the tensor product on the right. -/
theorem fuse_unit_right_of_jointlyMonic {r : ℕ} (e : DiscEmbeddings o (r + 1)) :
    ∀ (a : A) (T : Fin r → A), DiscValue.unitAt W.unit _ (Fin.cons a T) ≪≫
      W.value.cast rfl (X' := Fin.cons a (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _) ≪≫
      DiscValue.relabelAt (W.relabel (swapFirst r)) _ _ ≪≫
      DiscValue.fuseAt W.fuse e (Fin.cons a (Fin.cons (𝟙_ A) T)) ≪≫
      W.value.mapIso e (DiscTuple.consIso (ρ_ a) T) =
    W.value.transportMotion (DiscMotion.grow r (-1) (by simp)) e
      (DiscMotion.grow_neg_one_zero e) (DiscMotion.grow_one (-1) (by simp) e) _ := by
  refine forall_uncurry <| eq_of_jointlyMonic f (H _ _) (fun X => (X 0, Fin.tail X))
    (fun X => Fin.cons_self_tail X) (fun p q g => ?natural) fun j p => ?target
  case' natural => apply exists_natural
  case' target => apply exists_targets _ ((s j).fuse_unit_right e p.1 p.2)
  all_goals repeat' first
    | apply Hom.Commutes.trans
    | exact commutes_unitAt _ _ _
    | exact commutes_cast _ _ _ _ _
    | exact commutes_relabelAt _ _ _ _
    | exact commutes_fuseAt _ _ _
    | exact commutes_mapIso _ _ _ _ _
    | exact commutes_transportMotion _ _ _ _ _ _
    | exact funext (Fin.cases (conj_rightUnitor _) fun _ => conj_id _)

-- twelve laws are checked step by step in one definition
set_option maxHeartbeats 1200000 in
/-- Operations from which morphisms into cocones are jointly monomorphic on endomorphisms of the
values at one or more discs form a cocone, if renumbering by the identity and forgetting twice have
their laws at no discs. -/
def ofJointlyMonic
    (h0 : ∀ (e : DiscEmbeddings o 0) (X : Fin 0 → A), DiscValue.relabelAt (W.relabel 1) e X =
      W.value.cast (DiscConfiguration.relabel_one_precomp e) rfl)
    (h1 : ∀ (e : DiscEmbeddings o 2) (T : Fin 0 → A),
      DiscValue.unitAt W.unit _ T ≪≫ DiscValue.unitAt W.unit e _ =
        W.value.cast (DiscConfiguration.drop_drop e) rfl ≪≫
          DiscValue.unitAt W.unit _ T ≪≫ DiscValue.unitAt W.unit _ _ ≪≫
          W.value.cast rfl (X' := Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T) ∘ swapFirst 0)
            (DiscTuple.cons_swapFirst _ _ _) ≪≫
          DiscValue.relabelAt (W.relabel (swapFirst 0)) e _) :
    DiscCocone k A E o := by
  refine
  { value := W.value
    relabel := W.relabel
    fuse := W.fuse
    unit := W.unit
    preservesColimits := hc
    additive := ha
    linear := hl
    relabel_one := ?relabel_one
    relabel_mul := ?relabel_mul
    fuse_relabel := ?fuse_relabel
    unit_relabel := ?unit_relabel
    fuse_fuse := ?fuse_fuse
    unit_unit := ?unit_unit
    fuse_unit := ?fuse_unit
    fuse_assoc := ?fuse_assoc
    fuse_unit_left := fuse_unit_left_of_jointlyMonic W s f H
    fuse_unit_right := fuse_unit_right_of_jointlyMonic W s f H
    fuse_braiding := ?fuse_braiding
    turn_twist := ?turn_twist }
  case relabel_one =>
    intro r e
    cases r with
    | zero => exact h0 e
    | succ r => exact relabel_one_of_jointlyMonic W s f H e
  case' relabel_mul =>
    intro r τ τ' e
    rcases r with _ | r
    · intro X
      obtain rfl : τ = 1 := Subsingleton.elim _ _
      obtain rfl : τ' = 1 := Subsingleton.elim _ _
      refine (h0 e X).trans (Eq.symm ?_)
      refine (congrArg (_ ≪≫ ·) (congrArg₂ (· ≪≫ ·) (h0 _ _) (h0 e X))).trans ?_
      exact (congrArg (_ ≪≫ ·) (cast_trans _ _ _ _)).trans (cast_trans _ _ _ _)
    refine eq_of_jointlyMonic f (H _ _) (fun X => X ∘ ⇑(τ * τ').symm)
      (fun X => funext fun i => congrArg X ((τ * τ').symm_apply_apply i))
      (fun p q g => ?relabel_mul₁) fun j p => ?relabel_mul₂
    case' relabel_mul₁ => apply exists_natural
    case' relabel_mul₂ => apply exists_targets _ ((s j).relabel_mul τ τ' e p)
  case' fuse_relabel =>
    intro r τ e
    refine eq_of_jointlyMonic f (H _ _) (fun X => X ∘ ⇑(fixFirst (fixFirst τ)).symm)
      (fun X => funext fun i => congrArg X ((fixFirst (fixFirst τ)).symm_apply_apply i))
      (fun p q g => ?fuse_relabel₁) fun j p => ?fuse_relabel₂
    case' fuse_relabel₁ => apply exists_natural
    case' fuse_relabel₂ => apply exists_targets _ ((s j).fuse_relabel τ e p)
  case' unit_relabel =>
    intro r τ e
    rcases r with _ | r
    · intro X
      have hσ : fixFirst τ = 1 := Equiv.ext fun i => Fin.ext (by omega)
      obtain rfl : τ = 1 := Subsingleton.elim _ _
      refine (congrArg (· ≪≫ _) (h0 _ X)).trans (Eq.trans ?_ (congrArg
        (fun b => _ ≪≫ _ ≪≫ _ ≪≫ b)
        (relabelAt_eq hσ (relabel_one_of_jointlyMonic W s f H e _))).symm)
      rw [unitAt_eq (e := e) (e' := (DiscConfiguration.relabel (fixFirst 1)).precomp e) (X := X)
        (X' := X ∘ ⇑(1 : Equiv.Perm (Fin 0)))
        (by rw [hσ]; exact DiscConfiguration.relabel_one_precomp e) rfl]
      have key : ∀ {P Q R S T U : E} (u : S ≅ T) (p : P = S) (q : P = Q) (q' : Q = S)
          (a : T = U) (b : U = R) (c : R = T), eqToIso p ≪≫ u =
            eqToIso q ≪≫ (eqToIso q' ≪≫ u ≪≫ eqToIso a) ≪≫ eqToIso b ≪≫ eqToIso c := by
        intros
        subst_vars
        ext
        simp
      unfold DiscValue.cast
      exact key _ _ _ _ _ _ _
    refine eq_of_jointlyMonic f (H _ _) (fun X => X ∘ ⇑(τ).symm)
      (fun X => funext fun i => congrArg X ((τ).symm_apply_apply i)) (fun p q g => ?unit_relabel₁)
      fun j p => ?unit_relabel₂
    case' unit_relabel₁ => apply exists_natural
    case' unit_relabel₂ => apply exists_targets _ ((s j).unit_relabel τ e p)
  case' fuse_fuse =>
    intro r e
    refine forall_uncurry <| forall_uncurry <| forall_uncurry <| forall_uncurry <|
      eq_of_jointlyMonic f (H _ _)
      (fun X => ((((X 0, X 1), X 2), X 3), fun i => X i.succ.succ.succ.succ))
      (fun X => funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))
      (fun p q g => ?fuse_fuse₁) fun j p => ?fuse_fuse₂
    case' fuse_fuse₁ => apply exists_natural
    case' fuse_fuse₂ =>
      apply exists_targets _
        ((s j).fuse_fuse e p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
  case' unit_unit =>
    intro r e
    rcases r with _ | r
    · exact h1 e
    refine eq_of_jointlyMonic f (H _ _) id (fun _ => rfl) (fun p q g => ?unit_unit₁)
      fun j p => ?unit_unit₂
    case' unit_unit₁ => apply exists_natural
    case' unit_unit₂ => apply exists_targets _ ((s j).unit_unit e p)
  case' fuse_unit =>
    intro r e
    refine forall_uncurry <| forall_uncurry <|
      eq_of_jointlyMonic f (H _ _) (fun X => ((X 0, X 1), fun i => X i.succ.succ))
      (fun X => funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
      (fun p q g => ?fuse_unit₁) fun j p => ?fuse_unit₂
    case' fuse_unit₁ => apply exists_natural
    case' fuse_unit₂ => apply exists_targets _ ((s j).fuse_unit e p.1.1 p.1.2 p.2)
  case' fuse_assoc =>
    intro r e
    refine forall_uncurry <| forall_uncurry <| forall_uncurry <|
      eq_of_jointlyMonic f (H _ _) (fun X => (((X 0, X 1), X 2), fun i => X i.succ.succ.succ))
      (fun X => funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
      (fun p q g => ?fuse_assoc₁) fun j p => ?fuse_assoc₂
    case' fuse_assoc₁ => apply exists_natural
    case' fuse_assoc₂ => apply exists_targets _ ((s j).fuse_assoc e p.1.1.1 p.1.1.2 p.1.2 p.2)
  case' fuse_braiding =>
    intro r e
    refine forall_uncurry <| forall_uncurry <|
      eq_of_jointlyMonic f (H _ _) (fun X => ((X 0, X 1), fun i => X i.succ.succ))
      (fun X => funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
      (fun p q g => ?fuse_braiding₁) fun j p => ?fuse_braiding₂
    case' fuse_braiding₁ => apply exists_natural
    case' fuse_braiding₂ => apply exists_targets _ ((s j).fuse_braiding e p.1.1 p.1.2 p.2)
  case' turn_twist =>
    intro r e
    refine forall_uncurry <|
      eq_of_jointlyMonic f (H _ _) (fun X => (X 0, Fin.tail X))
      (fun X => Fin.cons_self_tail X)
      (fun p q g => ?turn_twist₁) fun j p => ?turn_twist₂
    case' turn_twist₁ => apply exists_natural
    case' turn_twist₂ => apply exists_targets _ ((s j).turn_twist e p.1 p.2)
  all_goals repeat' first
    | apply Hom.Commutes.trans
    | exact commutes_relabelAt _ _ _ _
    | exact commutes_fuseAt _ _ _
    | exact commutes_unitAt _ _ _
    | exact commutes_mapIso _ _ _ _ _
    | exact commutes_transportMotion _ _ _ _ _ _
    | exact commutes_cast _ _ _ _ _
    | exact unrelabel_mul _
    | exact funext fun _ => rfl
    | exact funext (Fin.cases rfl fun _ => rfl)
    | exact funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
    | exact funext (Fin.cases (conj_associator _ _ _) fun _ => conj_id _)
    | exact funext (Fin.cases (conj_braiding _ _) fun _ => conj_id _)
    | exact funext (Fin.cases (conj_twist _) fun _ => (conj_id _).symm)

end Constructors

end Canon.DiscCocone

end
