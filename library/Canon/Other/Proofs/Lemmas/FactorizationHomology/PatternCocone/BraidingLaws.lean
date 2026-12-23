import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.FuseLaws
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.MotionShadow

/-!
# The braiding and the twist of the values of discs on a gluing pattern

At round discs in the half plane the half turn of two discs is one positive crossing and the full
turn of a disc one turn. Splitting with these gives the braiding and the twist, and naturality in
isotopies extends this to all families of discs.

## Main results

* `Canon.DiscValue.heq_transportMotion_hom`: transport for values read through a map.
* `Canon.tensorListBlockIso_comp_map`: maps of blocks which are crossings inside the blocks.
* `Canon.GluingPattern.fuse_braiding_of_isShortDiscMap`: the law of the braiding.
* `Canon.GluingPattern.turn_twist`: the law of the twist.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u w w'

/-- Maps of the products over blocks which are positive braids inside each block make the positive
braid of the list of blocks. -/
theorem tensorListBlockIso_comp_map {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {α : Type w} {β : Type w'} {X : α → C} {B B' : β → List α} {Y Y' : β → C}
    (e : ∀ b, tensorList X (B b) ≅ Y b) (e' : ∀ b, tensorList X (B' b) ≅ Y' b)
    (g : ∀ b, Y b ⟶ Y' b) (hp : ∀ b, (B b).Perm (B' b))
    (he : ∀ b, (B b).Nodup → (e b).hom ≫ g b = (positiveBraid X (hp b)).hom ≫ (e' b).hom) :
    ∀ (L : List β), (L.flatMap B).Nodup → ∀ h : (L.flatMap B).Perm (L.flatMap B'),
      (tensorListBlockIso X B e L).hom ≫ tensorListMap g L =
        (positiveBraid X h).hom ≫ (tensorListBlockIso X B' e' L).hom
  | [], _, h => by
    have key {x : C} {p : x ⟶ x} (hp : p = 𝟙 x) : (𝟙 x ≫ 𝟙 x) ≫ 𝟙 x = p ≫ 𝟙 x ≫ 𝟙 x := by
      simp [hp]
    exact key (congrArg Iso.hom (positiveBraid_refl (f := X) List.nodup_nil h))
  | b :: L, hn, h => by
    simp only [List.flatMap_cons] at hn
    have hL := hn.of_append_right
    have hp' : (L.flatMap B).Perm (L.flatMap B') := List.Perm.flatMap_left L fun a _ => hp a
    have h₁ := tensorListBlockIso_comp_map e e' g hp he L hL hp'
    have h₂ : (positiveBraid X ((hp b).append hp')).hom ≫
        (tensorListAppendIso X (B' b) (L.flatMap B')).hom = _ :=
      positiveBraid_append (f := X) hn (hp b) hp'
    have key {W W' P Q P' Q' R S R' S' : C} {ap : W ⟶ P ⊗ Q} {ap' : W' ⟶ P' ⊗ Q'} {pb : W ⟶ W'}
        {pl : P ⟶ P'} {pr : Q ⟶ Q'} {u : P ⟶ R} {v : Q ⟶ S} {g : R ⟶ R'} {m : S ⟶ S'}
        {u' : P' ⟶ R'} {v' : Q' ⟶ S'} (h₂ : pb ≫ ap' = ap ≫ (pl ⊗ₘ pr)) (hu : u ≫ g = pl ≫ u')
        (hv : v ≫ m = pr ≫ v') :
        (ap ≫ (u ⊗ₘ v)) ≫ (g ⊗ₘ m) = pb ≫ ap' ≫ (u' ⊗ₘ v') := by
      rw [reassoc_of% h₂, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        hu, hv]
    rw [tensorListBlockIso_cons, tensorListBlockIso_cons]
    exact key h₂ (he b hn.of_append_left) h₁

/-- Transport along a motion, for values read through a map of families of discs. -/
theorem DiscValue.heq_transportMotion_hom {A E M : Type*} [Category A] [Category E]
    [TopologicalSpace M] {o : SurfaceOrientation M} {V : DiscValue A E o} {s r : ℕ} {Z : Type*}
    {_ : TopologicalSpace Z} {f : C(DiscEmbeddings o s, Z)}
    {W : FundamentalGroupoid Z ⥤ (Fin s → A) ⥤ E} (hV : V s = FundamentalGroupoid.map f ⋙ W)
    {m : DiscMotion s r} {e : DiscEmbeddings o r} {x y : DiscEmbeddings o s}
    {hx : (m.config 0).precomp e = x} {hy : (m.config 1).precomp e = y}
    {g : W.obj ⟨f x⟩ ⟶ W.obj ⟨f y⟩}
    (h : W.map (GluingPattern.pathHom ((m.path e hx hy).map f.continuous)) = g) (X : Fin s → A) :
    HEq (V.transportMotion m e hx hy X).hom (g.app X) := by
  subst h
  show HEq (((V s).map (GluingPattern.pathHom (m.path e hx hy))).app X) _
  rw [hV]
  rfl

namespace GluingPattern

open ListedMove

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J) {r : ℕ} [∀ r, PathConnectedSpace (DiscEmbeddings P.orientation r)]

/-- An anticlockwise full turn of the first disc is the twist. -/
theorem turn_twist (e : DiscEmbeddings P.orientation (r + 1)) (x : A) (T : Fin r → A) :
    (P.patternDiscValue hJ).transportMotion (DiscMotion.fullTurn r) e
        (DiscMotion.fullTurn_zero e) (DiscMotion.fullTurn_one e) (Fin.cons x T) =
      (P.patternDiscValue hJ).mapIso e (DiscTuple.consIso (BalancedBraided.twist x) T) := by
  let V := P.patternDiscValue hJ
  refine Iso.ext ?_
  have hβ : DiscValue.IsIsotopyNatural (V := V) (ContinuousMap.id _) (ContinuousMap.id _)
      fun e => V.mapIso e (DiscTuple.consIso (BalancedBraided.twist x) T) :=
    DiscValue.isIsotopyNatural_mapIso (V := V) (ContinuousMap.id _) _
  have hα : DiscValue.IsIsotopyNatural (V := V) (X := (Fin.cons x T : Fin (r + 1) → A))
      (Y := (Fin.cons x T : Fin (r + 1) → A)) (ContinuousMap.id _) (ContinuousMap.id _) fun e =>
      V.transportMotion (DiscMotion.fullTurn r) e
        (DiscMotion.fullTurn_zero e) (DiscMotion.fullTurn_one e) (Fin.cons x T) :=
    DiscValue.isIsotopyNatural_transportMotion (DiscMotion.fullTurn r) _ _
      (fun e => DiscMotion.fullTurn_zero e) (fun e => DiscMotion.fullTurn_one e) _
  obtain ⟨e₀, b, hb, -⟩ := P.exists_isHalfPlaneRound (r + 1)
  -- the values at both labels differ by the twist only
  have h₀ : (V.transportMotion (DiscMotion.fullTurn r) e₀ (DiscMotion.fullTurn_zero e₀)
      (DiscMotion.fullTurn_one e₀) (Fin.cons x T)).hom =
        (V.mapIso e₀ (DiscTuple.consIso (BalancedBraided.twist x) T)).hom := by
    refine (eq_of_heq (DiscValue.heq_transportMotion_hom (V := V) (f := P.shadow (r + 1))
      rfl (hb.patternValue_map_fullTurn hJ) _)).trans ?_
    refine congrArg ((value a (keyList (P.key (P.shadow (r + 1) e₀)))).map
      (X := (Fin.cons x T : Fin (r + 1) → A)) (Y := (Fin.cons x T : Fin (r + 1) → A)))
      (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · show (twistPower ((Pi.single 0 1 : Fin (r + 1) → ℤ) 0) x).hom =
        (BalancedBraided.twist x).hom
      rw [Pi.single_eq_same, twistPower_one]
    · show (twistPower ((Pi.single 0 1 : Fin (r + 1) → ℤ) j.succ) (T j)).hom = 𝟙 (T j)
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), twistPower_zero, Iso.refl_hom]
  exact congrArg Iso.hom (hα.eq_of_app hβ e₀ (Iso.ext h₀) e)

section Braiding

variable {R : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)),
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ P.patternDiscValue hJ r ⋙
      (Functor.whiskeringLeft _ _ _).obj (DiscTuple.relabel A τ) ≅ P.patternDiscValue hJ r}
  {S : ∀ r, FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙
      P.patternDiscValue hJ (r + 2) ≅
    P.patternDiscValue hJ (r + 1) ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.merge A r)}
  (hR : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings P.orientation r) (X : Fin r → A),
    IsShortDiscMap hJ (fun b => [τ.symm b]) (DiscValue.relabelAt (R τ) e X).hom)
  (hS : ∀ {r : ℕ} (e : DiscEmbeddings P.orientation (r + 1)) (b : Fin (r + 1) → ℝ),
    P.IsHalfPlaneRound e b → ∀ X : Fin (r + 2) → A,
      IsShortDiscMap hJ (DiscTuple.mergeBlocks r) (DiscValue.fuseAt S e X).hom)

include hR hS

/-- An anticlockwise half turn of two discs is the braiding. -/
theorem fuse_braiding_of_isShortDiscMap (e : DiscEmbeddings P.orientation (r + 1)) (x y : A)
    (T : Fin r → A) :
    DiscValue.fuseAt S e (Fin.cons x (Fin.cons y T)) ≪≫
        (P.patternDiscValue hJ).mapIso e (DiscTuple.consIso (β_ x y) T) =
      (P.patternDiscValue hJ).transportMotion (DiscMotion.halfTurn r) e
          (DiscMotion.halfTurn_zero e) (DiscMotion.halfTurn_one e) _ ≪≫
        (P.patternDiscValue hJ).cast rfl (X' := Fin.cons y (Fin.cons x T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (R (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt S e (Fin.cons y (Fin.cons x T)) := by
  let pp := (DiscConfiguration.pair r).precomp (o := P.orientation)
  let sF := (DiscConfiguration.relabel (swapFirst r)).precomp (o := P.orientation)
  refine P.eq_of_isHalfPlaneRound (f := pp) (g := ContinuousMap.id _)
    ((DiscValue.isIsotopyNatural_fuseAt S (Fin.cons x (Fin.cons y T))).trans
      (DiscValue.isIsotopyNatural_mapIso _ (DiscTuple.consIso (β_ x y) T)))
    ((DiscValue.isIsotopyNatural_transportMotion (DiscMotion.halfTurn r) pp (sF.comp pp)
        (fun e => DiscMotion.halfTurn_zero e) (fun e => DiscMotion.halfTurn_one e)
        (Fin.cons x (Fin.cons y T))).trans
      ((DiscValue.isIsotopyNatural_cast (fun _ => rfl) (DiscTuple.cons_swapFirst x y T)).trans
        (((DiscValue.isIsotopyNatural_relabelAt (R (swapFirst r))
            (Fin.cons y (Fin.cons x T))).comp pp).trans
          (DiscValue.isIsotopyNatural_fuseAt S (Fin.cons y (Fin.cons x T))))))
    (fun e b hb => ?_) e
  let X : Fin (r + 2) → A := Fin.cons x (Fin.cons y T)
  obtain ⟨e₁, h₁, he₁, eq₁⟩ := hS e b hb X
  obtain ⟨e₂, h₂, he₂, eq₂⟩ :=
    (isShortDiscMap_cast hJ rfl (DiscTuple.cons_swapFirst x y T)).comp
      ((hR (swapFirst r) _ (Fin.cons y (Fin.cons x T))).comp
        (hS e b hb (Fin.cons y (Fin.cons x T))) fun b => .inr fun c _ => rfl)
      fun b => .inr fun c _ => rfl
  refine Iso.ext ((congrArg (· ≫ _) eq₁).trans (Eq.trans ?_ (congrArg (_ ≫ ·) eq₂).symm))
  refine Eq.trans ?_ (congrArg (· ≫ _) (eq_of_heq (DiscValue.heq_transportMotion_hom
    (V := P.patternDiscValue hJ) (f := P.shadow (r + 2)) rfl
    (hb.patternValue_map_halfTurn hJ _ _) _)).symm)
  let L := keyList (P.key (P.shadow (r + 1) e))
  let B' : Fin (r + 1) → List (Fin (r + 2)) := fun c => List.flatMap (fun b => [b])
    (List.flatMap (fun b => [(swapFirst r).symm b]) (DiscTuple.mergeBlocks r c))
  have hp : ∀ c, (DiscTuple.mergeBlocks r c).Perm (B' c) := fun c => by
    induction c using Fin.cases with
    | zero => exact List.Perm.swap 1 0 []
    | succ i => exact List.Perm.refl _
  have key : ∀ {L₁ L₂ : List (Fin (r + 2))} (p : L₁.Perm L₂) (_ : L₁.Nodup)
      (h₁ : L₁ = L.flatMap (DiscTuple.mergeBlocks r)) (h₂ : L₂ = L.flatMap B'),
      (freeModule a).map
          (eqToHom (congrArg (tensorList X) h₁) ≫ (tensorListBlockIso X _ e₁ L).hom) ≫
        (freeModule a).map
          (tensorListMap (fun i => (DiscTuple.consIso (β_ x y) T).hom i) L) =
      (freeModule a).map (positiveBraid X p).hom ≫ (freeModule a).map
          (eqToHom (congrArg (tensorList X) h₂) ≫ (tensorListBlockIso X B' e₂ L).hom) := by
    intro L₁ L₂ p hn h₁ h₂
    subst h₁ h₂
    simp only [eqToHom_refl, Category.id_comp]
    refine (((freeModule a).map_comp _ _).symm.trans (congrArg (freeModule a).map
      (tensorListBlockIso_comp_map e₁ e₂
        (fun i => (DiscTuple.consIso (β_ x y) T).hom i) hp (fun c hc => ?_) L hn p))).trans
          ((freeModule a).map_comp _ _)
    induction c using Fin.cases with
    | zero =>
      have u₁ : (e₁ 0).hom = x ◁ (ρ_ y).hom :=
        (he₁ 0).unique (IsShortProduct.pair (X := X) 0 1)
      have u₂ : (e₂ 0).hom = y ◁ (ρ_ x).hom :=
        (he₂ 0).unique (IsShortProduct.pair (X := X) 1 0)
      have hbr : (positiveBraid X (hp 0)).hom = (braidingFront x y (𝟙_ A)).hom :=
        positiveBraid_swap_front (f := X) 0 1 [] hc (hp 0)
      have main : x ◁ (ρ_ y).hom ≫ (β_ x y).hom =
          (braidingFront x y (𝟙_ A)).hom ≫ y ◁ (ρ_ x).hom := by
        simp [braidingFront]
      exact (congrArg (· ≫ _) u₁).trans (main.trans (congrArg₂ (· ≫ ·) hbr.symm u₂.symm))
    | succ i =>
      have u₁ : (e₁ i.succ).hom = (ρ_ (T i)).hom :=
        (he₁ i.succ).unique (IsShortProduct.single (X := X) i.succ.succ)
      have u₂ : (e₂ i.succ).hom = (ρ_ (T i)).hom :=
        (he₂ i.succ).unique (IsShortProduct.single (X := X) i.succ.succ)
      have hbr : (positiveBraid X (hp i.succ)).hom = 𝟙 (T i ⊗ 𝟙_ A) :=
        congrArg Iso.hom (positiveBraid_refl (f := X) hc (hp i.succ))
      exact (congrArg (· ≫ _) u₁).trans ((Category.comp_id _).trans
        ((Category.id_comp _).symm.trans (congrArg₂ (· ≫ ·) hbr.symm u₂.symm)))
  exact key (keyList_perm _ _) (nodup_keyList _) h₁ h₂

end Braiding

end GluingPattern

end Canon

end
