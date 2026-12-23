import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.HalfPlaneFuse
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.IsotopyNatural
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpPair
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.ShortBlocks
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Subfamily

/-!
# Fusion with renumbering, fusion and forgetting

At round discs in the half plane renumbering, fusion and forgetting identify every disc with a short
block of discs. So the laws between them are equations between blocks there, and naturality
in isotopies extends them to all families of discs.

## Main definitions

* `Canon.GluingPattern.IsShortDiscMap`: maps of values of discs given by short blocks.

## Main results

* `Canon.GluingPattern.isShortDiscMap_patternFuse`: fusion is such a map at round discs.
* `Canon.GluingPattern.fuse_relabel_of_isShortDiscMap`,
  `Canon.GluingPattern.fuse_fuse_of_isShortDiscMap`,
  `Canon.GluingPattern.fuse_unit_of_isShortDiscMap`: the laws of a cocone.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.GluingPattern

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J)

/-- A map of values at families of discs which identifies every disc with a short block. -/
def IsShortDiscMap {r r' : ℕ} {e' : DiscEmbeddings P.orientation r'}
    {e : DiscEmbeddings P.orientation r} {X : Fin r' → A} {Y : Fin r → A}
    (B : Fin r → List (Fin r'))
    (m : (P.patternDiscValue hJ).obj e' X ⟶ (P.patternDiscValue hJ).obj e Y) : Prop :=
  ListedMove.IsShortBlockMap a (L' := keyList (P.key (P.shadow r' e')))
    (L := keyList (P.key (P.shadow r e))) X Y B m

variable {hJ} {r r' r'' : ℕ} {e'' : DiscEmbeddings P.orientation r''}
  {e' : DiscEmbeddings P.orientation r'} {e : DiscEmbeddings P.orientation r}
  {X' : Fin r'' → A} {X : Fin r' → A} {Y : Fin r → A}

theorem IsShortDiscMap.comp {B : Fin r → List (Fin r')} {B' : Fin r' → List (Fin r'')}
    {m' : (P.patternDiscValue hJ).obj e'' X' ⟶ (P.patternDiscValue hJ).obj e' X}
    {m : (P.patternDiscValue hJ).obj e' X ⟶ (P.patternDiscValue hJ).obj e Y}
    (h' : IsShortDiscMap hJ B' m') (h : IsShortDiscMap hJ B m)
    (hlen : ∀ b, (B b).length ≤ 1 ∨ ∀ c ∈ B b, (B' c).length = 1) :
    IsShortDiscMap hJ (fun b => (B b).flatMap B') (m' ≫ m) :=
  ListedMove.IsShortBlockMap.comp h' h hlen

theorem IsShortDiscMap.iso_unique {B B' : Fin r → List (Fin r')}
    {m m' : (P.patternDiscValue hJ).obj e' X ≅ (P.patternDiscValue hJ).obj e Y}
    (h : IsShortDiscMap hJ B m.hom) (h' : IsShortDiscMap hJ B' m'.hom) (hB : ∀ b, B b = B' b) :
    m = m' :=
  Iso.ext (ListedMove.IsShortBlockMap.unique h h' hB)

variable (hJ)

/-- Identifications keep every disc. -/
theorem isShortDiscMap_cast {e e' : DiscEmbeddings P.orientation r} {X X' : Fin r → A}
    (he : e = e') (hX : X = X') :
    IsShortDiscMap hJ (fun b => [b]) ((P.patternDiscValue hJ).cast he hX).hom :=
  ListedMove.isShortBlockMap_eqToHom id (fun _ => rfl) (by rw [he, List.map_id]) (congrFun hX)
    (show (P.patternDiscValue hJ).obj e X = (P.patternDiscValue hJ).obj e' X' by rw [he, hX])

/-- An identification of values renumbers the discs. -/
theorem isShortDiscMap_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings P.orientation r)
    (X : Fin r → A)
    (h : (P.patternDiscValue hJ).obj ((DiscConfiguration.relabel τ).precomp e) (X ∘ τ) =
      (P.patternDiscValue hJ).obj e X) :
    IsShortDiscMap hJ (fun b => [τ.symm b]) (eqToHom h) := by
  refine ListedMove.isShortBlockMap_eqToHom (X := X ∘ τ) (Y := X) τ.symm (fun _ => rfl) ?_
    (fun b => congrArg X (τ.apply_symm_apply b)) h
  have hk : keyList (P.key (P.shadow r e)) =
      (keyList (P.key (P.shadow r e) ∘ τ)).flatMap (DiscTuple.relabelBlocks τ) :=
    keyList_relabel (P.injective_key _) τ
  have h₂ : P.key (P.shadow r ((DiscConfiguration.relabel τ).precomp e)) =
      P.key (P.shadow r e) ∘ τ :=
    (congrArg P.key (P.shadow_relabel_precomp τ e)).trans (P.key_subfamily τ.injective _)
  show keyList (P.key (P.shadow r ((DiscConfiguration.relabel τ).precomp e))) =
    (keyList (P.key (P.shadow r e))).map τ.symm
  rw [h₂, hk]
  simp [DiscTuple.relabelBlocks, List.map_flatMap]

/-- Fusion at round discs in the half plane splits the first disc. -/
theorem isShortDiscMap_patternFuse (hf : P.IsFusionNatural hJ)
    {e : DiscEmbeddings P.orientation (r + 1)} {b : Fin (r + 1) → ℝ}
    (hb : P.IsHalfPlaneRound e b) (X : Fin (r + 2) → A) :
    IsShortDiscMap hJ (DiscTuple.mergeBlocks r)
      (DiscValue.fuseAt (V := P.patternDiscValue hJ) (P.patternFuse hf) e X).hom := by
  show IsShortDiscMap hJ (e' := (DiscConfiguration.pair r).precomp e) (e := e) (X := X)
    (Y := (DiscTuple.merge A r).obj X) (DiscTuple.mergeBlocks r)
    (((P.patternFuse hf r).hom.app ⟨e⟩).app X)
  rw [patternFuse_app_halfPlane hf hb]
  exact ListedMove.isShortBlockMap_blockValueIso (DiscTuple.mergeBlockIso A)
    DiscTuple.isShortProduct_mergeBlockIso (keyList_pair hb) X

variable (P)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] in
/-- Two natural families which agree at round discs in the half plane agree. -/
theorem eq_of_isHalfPlaneRound {E : Type*} [Category E] {V : DiscValue A E P.orientation}
    {q s t : ℕ} [PathConnectedSpace (DiscEmbeddings P.orientation q)]
    {f : C(DiscEmbeddings P.orientation q, DiscEmbeddings P.orientation s)}
    {g : C(DiscEmbeddings P.orientation q, DiscEmbeddings P.orientation t)}
    {X : Fin s → A} {Y : Fin t → A} {α β : ∀ e, V.obj (f e) X ≅ V.obj (g e) Y}
    (hα : DiscValue.IsIsotopyNatural f g α) (hβ : DiscValue.IsIsotopyNatural f g β)
    (h : ∀ e b, P.IsHalfPlaneRound e b → α e = β e) (e : DiscEmbeddings P.orientation q) :
    α e = β e := by
  obtain ⟨e₀, b, hb, -⟩ := P.exists_isHalfPlaneRound q
  exact hα.eq_of_app hβ e₀ (h e₀ b hb) e

variable {P} [∀ r, PathConnectedSpace (DiscEmbeddings P.orientation r)]

section Laws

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

/-- Fusion commutes with renumbering the other discs. -/
theorem fuse_relabel_of_isShortDiscMap (τ : Equiv.Perm (Fin r))
    (e : DiscEmbeddings P.orientation (r + 1)) (X : Fin (r + 2) → A) :
    DiscValue.relabelAt (R (fixFirst (fixFirst τ))) _ X ≪≫ DiscValue.fuseAt S e X =
      (P.patternDiscValue hJ).cast (DiscConfiguration.pair_relabel τ e) rfl ≪≫
        DiscValue.fuseAt S _ _ ≪≫
        (P.patternDiscValue hJ).cast rfl (DiscTuple.merge_fixFirst τ X) ≪≫
        DiscValue.relabelAt (R (fixFirst τ)) e _ := by
  let φ := (DiscConfiguration.relabel (fixFirst τ)).precomp
    (o := P.orientation)
  refine P.eq_of_isHalfPlaneRound
    (f := (DiscConfiguration.relabel (fixFirst (fixFirst τ))).precomp.comp
      (DiscConfiguration.pair r).precomp)
    (g := ContinuousMap.id _)
    (((DiscValue.isIsotopyNatural_relabelAt (R (fixFirst (fixFirst τ))) X).comp _).trans
      (DiscValue.isIsotopyNatural_fuseAt S X))
    ((DiscValue.isIsotopyNatural_cast (g := (DiscConfiguration.pair r).precomp.comp φ)
        (fun e => DiscConfiguration.pair_relabel τ e) rfl).trans
      (((DiscValue.isIsotopyNatural_fuseAt S _).comp φ).trans
        ((DiscValue.isIsotopyNatural_cast (fun _ => rfl) (DiscTuple.merge_fixFirst τ X)).trans
          (DiscValue.isIsotopyNatural_relabelAt (R (fixFirst τ)) _))))
    (fun e b hb => ?_) e
  have h₁ := (hR (fixFirst (fixFirst τ)) ((DiscConfiguration.pair r).precomp e) X).comp
    (hS e b hb X) fun b => .inr fun c _ => rfl
  have h₂ := (isShortDiscMap_cast hJ (DiscConfiguration.pair_relabel τ e) rfl).comp
    ((hS _ _ (hb.relabel (fixFirst τ)) (X ∘ fixFirst (fixFirst τ))).comp
      ((isShortDiscMap_cast hJ rfl (DiscTuple.merge_fixFirst τ X)).comp
        (hR (fixFirst τ) e _) fun b => .inl le_rfl) fun b => .inl le_rfl)
    fun b => .inr fun c _ => rfl
  refine IsShortDiscMap.iso_unique h₁ h₂ (Fin.cases rfl fun i => ?_)
  simp [DiscTuple.mergeBlocks, fixFirst]

/-- Fusions in two discs commute. -/
theorem fuse_fuse_of_isShortDiscMap (e : DiscEmbeddings P.orientation (r + 2)) (a' b' c' d' : A)
    (T : Fin r → A) :
    DiscValue.fuseAt S _ (Fin.cons a' (Fin.cons b' (Fin.cons c' (Fin.cons d' T)))) ≪≫
      (P.patternDiscValue hJ).cast rfl
        (X' := Fin.cons d' (Fin.cons c' (Fin.cons (a' ⊗ b') T)) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      DiscValue.relabelAt (R (swapOuter r)) _ _ ≪≫
      DiscValue.fuseAt S e (Fin.cons d' (Fin.cons c' (Fin.cons (a' ⊗ b') T))) =
      (P.patternDiscValue hJ).cast (DiscConfiguration.pair_pair e)
        (X' := Fin.cons d' (Fin.cons c' (Fin.cons b' (Fin.cons a' T))) ∘ reverseFour r)
        (DiscTuple.cons_reverseFour _ _ _ _ _) ≪≫
      DiscValue.relabelAt (R (reverseFour r)) _ _ ≪≫
      DiscValue.fuseAt S _ _ ≪≫
      (P.patternDiscValue hJ).cast rfl
        (X' := Fin.cons a' (Fin.cons b' (Fin.cons (d' ⊗ c') T)) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      DiscValue.relabelAt (R (swapOuter r)) _ _ ≪≫
      DiscValue.fuseAt S _ _ ≪≫
      (P.patternDiscValue hJ).cast rfl
        (X' := Fin.cons (d' ⊗ c') (Fin.cons (a' ⊗ b') T) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _) ≪≫
      DiscValue.relabelAt (R (swapFirst r)) e _ := by
  let p₁ := (DiscConfiguration.pair (r + 1)).precomp (o := P.orientation)
  let p₂ := (DiscConfiguration.pair (r + 2)).precomp (o := P.orientation)
  let sO := (DiscConfiguration.relabel (swapOuter r)).precomp (o := P.orientation)
  let sF := (DiscConfiguration.relabel (swapFirst r)).precomp (o := P.orientation)
  let rv := (DiscConfiguration.relabel (reverseFour r)).precomp (o := P.orientation)
  refine P.eq_of_isHalfPlaneRound (f := p₂.comp (sO.comp p₁)) (g := ContinuousMap.id _)
    (((DiscValue.isIsotopyNatural_fuseAt S
        (Fin.cons a' (Fin.cons b' (Fin.cons c' (Fin.cons d' T))))).comp (sO.comp p₁)).trans
      ((DiscValue.isIsotopyNatural_cast (fun _ => rfl)
          (DiscTuple.cons_swapOuter (a' ⊗ b') c' d' T)).trans
        (((DiscValue.isIsotopyNatural_relabelAt (R (swapOuter r))
            (Fin.cons d' (Fin.cons c' (Fin.cons (a' ⊗ b') T)))).comp p₁).trans
          (DiscValue.isIsotopyNatural_fuseAt S
            (Fin.cons d' (Fin.cons c' (Fin.cons (a' ⊗ b') T)))))))
    ((DiscValue.isIsotopyNatural_cast (g := rv.comp (p₂.comp (sO.comp (p₁.comp sF))))
        (fun e => DiscConfiguration.pair_pair e)
        (DiscTuple.cons_reverseFour a' b' c' d' T)).trans
      (((DiscValue.isIsotopyNatural_relabelAt (R (reverseFour r))
          (Fin.cons d' (Fin.cons c' (Fin.cons b' (Fin.cons a' T))))).comp
          (p₂.comp (sO.comp (p₁.comp sF)))).trans
        (((DiscValue.isIsotopyNatural_fuseAt S
            (Fin.cons d' (Fin.cons c' (Fin.cons b' (Fin.cons a' T))))).comp
            (sO.comp (p₁.comp sF))).trans
          ((DiscValue.isIsotopyNatural_cast (fun _ => rfl)
              (DiscTuple.cons_swapOuter (d' ⊗ c') b' a' T)).trans
            (((DiscValue.isIsotopyNatural_relabelAt (R (swapOuter r))
                (Fin.cons a' (Fin.cons b' (Fin.cons (d' ⊗ c') T)))).comp (p₁.comp sF)).trans
              (((DiscValue.isIsotopyNatural_fuseAt S
                  (Fin.cons a' (Fin.cons b' (Fin.cons (d' ⊗ c') T)))).comp sF).trans
                ((DiscValue.isIsotopyNatural_cast (fun _ => rfl)
                    (DiscTuple.cons_swapFirst (a' ⊗ b') (d' ⊗ c') T)).trans
                  (DiscValue.isIsotopyNatural_relabelAt (R (swapFirst r))
                    (Fin.cons (d' ⊗ c') (Fin.cons (a' ⊗ b') T))))))))))
    (fun e b hb => ?_) e
  have hsF := hb.relabel (swapFirst r)
  have h₁ := (hS _ _ (hb.pair.relabel (swapOuter r))
      (Fin.cons a' (Fin.cons b' (Fin.cons c' (Fin.cons d' T))))).comp
    ((isShortDiscMap_cast hJ rfl (DiscTuple.cons_swapOuter (a' ⊗ b') c' d' T)).comp
      ((hR (swapOuter r) _ (Fin.cons d' (Fin.cons c' (Fin.cons (a' ⊗ b') T)))).comp
        (hS e b hb (Fin.cons d' (Fin.cons c' (Fin.cons (a' ⊗ b') T)))) fun b => .inr fun c _ => rfl)
      fun b => .inr fun c _ => rfl)
    (Fin.cases (.inr (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩))
      fun i => .inl le_rfl)
  have h₂ := (isShortDiscMap_cast hJ (DiscConfiguration.pair_pair e)
        (DiscTuple.cons_reverseFour a' b' c' d' T)).comp
      ((hR (reverseFour r) _ (Fin.cons d' (Fin.cons c' (Fin.cons b' (Fin.cons a' T))))).comp
        ((hS _ _ (hsF.pair.relabel (swapOuter r))
            (Fin.cons d' (Fin.cons c' (Fin.cons b' (Fin.cons a' T))))).comp
          ((isShortDiscMap_cast hJ rfl (DiscTuple.cons_swapOuter (d' ⊗ c') b' a' T)).comp
            ((hR (swapOuter r) _ (Fin.cons a' (Fin.cons b' (Fin.cons (d' ⊗ c') T)))).comp
              ((hS _ _ hsF (Fin.cons a' (Fin.cons b' (Fin.cons (d' ⊗ c') T)))).comp
                ((isShortDiscMap_cast hJ rfl
                    (DiscTuple.cons_swapFirst (a' ⊗ b') (d' ⊗ c') T)).comp
                  (hR (swapFirst r) e (Fin.cons (d' ⊗ c') (Fin.cons (a' ⊗ b') T)))
                  fun b => .inl le_rfl) fun b => .inl le_rfl)
              fun b => .inr fun c _ => rfl) fun b => .inr fun c _ => rfl)
          (Fin.cases (.inl le_rfl)
            (Fin.cases (.inr (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩))
              fun i => .inl le_rfl)))
        fun b => .inr fun c _ => rfl) fun b => .inr fun c _ => rfl
  exact IsShortDiscMap.iso_unique h₁ h₂ (Fin.cases rfl (Fin.cases rfl fun i => rfl))

variable {U : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙
      P.patternDiscValue hJ r ≅
    P.patternDiscValue hJ (r + 1) ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.addUnit A r)}
  (hU : ∀ {r : ℕ} (e : DiscEmbeddings P.orientation (r + 1)) (b : Fin (r + 1) → ℝ),
    P.IsHalfPlaneRound e b → ∀ X : Fin r → A,
      IsShortDiscMap hJ (DiscTuple.addUnitBlocks r) (DiscValue.unitAt U e X).hom)

include hU

/-- Fusion commutes with forgetting another disc. -/
theorem fuse_unit_of_isShortDiscMap (e : DiscEmbeddings P.orientation (r + 2)) (a' b' : A)
    (T : Fin r → A) :
    DiscValue.fuseAt S _ (Fin.cons a' (Fin.cons b' T)) ≪≫ DiscValue.unitAt U _ _ ≪≫
        (P.patternDiscValue hJ).cast rfl
          (X' := Fin.cons (a' ⊗ b') (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
            (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (R (swapFirst r)) e _ =
      (P.patternDiscValue hJ).cast (DiscConfiguration.pair_drop e)
          (X' := Fin.cons b' (Fin.cons a' T) ∘ swapFirst r) (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (R (swapFirst r)) _ _ ≪≫ DiscValue.unitAt U _ _ ≪≫
        (P.patternDiscValue hJ).cast rfl
          (X' := Fin.cons a' (Fin.cons b' (Fin.cons (𝟙_ A) T)) ∘ swapOuter r)
            (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
        DiscValue.relabelAt (R (swapOuter r)) _ _ ≪≫
        DiscValue.fuseAt S e (Fin.cons a' (Fin.cons b' (Fin.cons (𝟙_ A) T))) := by
  let pp := (DiscConfiguration.pair (r + 1)).precomp (o := P.orientation)
  let dd := (DiscConfiguration.drop (r + 1)).precomp (o := P.orientation)
  let dd' := (DiscConfiguration.drop (r + 2)).precomp (o := P.orientation)
  let p' := (DiscConfiguration.pair r).precomp (o := P.orientation)
  let sF := (DiscConfiguration.relabel (swapFirst r)).precomp (o := P.orientation)
  let sO := (DiscConfiguration.relabel (swapOuter r)).precomp (o := P.orientation)
  refine P.eq_of_isHalfPlaneRound (f := p'.comp (dd.comp sF)) (g := ContinuousMap.id _)
    (((DiscValue.isIsotopyNatural_fuseAt S (Fin.cons a' (Fin.cons b' T))).comp (dd.comp sF)).trans
      (((DiscValue.isIsotopyNatural_unitAt U (Fin.cons (a' ⊗ b') T)).comp sF).trans
        ((DiscValue.isIsotopyNatural_cast (fun _ => rfl)
            (DiscTuple.cons_swapFirst (𝟙_ A) (a' ⊗ b') T)).trans
          (DiscValue.isIsotopyNatural_relabelAt (R (swapFirst r))
            (Fin.cons (a' ⊗ b') (Fin.cons (𝟙_ A) T))))))
    ((DiscValue.isIsotopyNatural_cast
        (g := (DiscConfiguration.relabel (swapFirst r)).precomp.comp
          ((DiscConfiguration.drop (r + 2)).precomp.comp (sO.comp pp)))
        (fun e => DiscConfiguration.pair_drop e) (DiscTuple.cons_swapFirst a' b' T)).trans
      (((DiscValue.isIsotopyNatural_relabelAt (R (swapFirst r))
          (Fin.cons b' (Fin.cons a' T))).comp (dd'.comp (sO.comp pp))).trans
        (((DiscValue.isIsotopyNatural_unitAt U
            (Fin.cons b' (Fin.cons a' T))).comp (sO.comp pp)).trans
          ((DiscValue.isIsotopyNatural_cast (fun _ => rfl)
              (DiscTuple.cons_swapOuter (𝟙_ A) b' a' T)).trans
            (((DiscValue.isIsotopyNatural_relabelAt (R (swapOuter r))
                (Fin.cons a' (Fin.cons b' (Fin.cons (𝟙_ A) T)))).comp pp).trans
              (DiscValue.isIsotopyNatural_fuseAt S
                (Fin.cons a' (Fin.cons b' (Fin.cons (𝟙_ A) T)))))))))
    (fun e b hb => ?_) e
  have hsF := hb.relabel (swapFirst r)
  have h₁ := (hS _ _ hsF.drop (Fin.cons a' (Fin.cons b' T))).comp
    ((hU _ _ hsF (Fin.cons (a' ⊗ b') T)).comp
      ((isShortDiscMap_cast hJ rfl (DiscTuple.cons_swapFirst (𝟙_ A) (a' ⊗ b') T)).comp
        (hR (swapFirst r) e (Fin.cons (a' ⊗ b') (Fin.cons (𝟙_ A) T))) fun b => .inl le_rfl)
      fun b => .inl le_rfl)
    (Fin.cases (.inl le_rfl) (Fin.cases (.inl (Nat.zero_le _)) fun i => .inl le_rfl))
  have h₂ := (isShortDiscMap_cast hJ (DiscConfiguration.pair_drop e)
      (DiscTuple.cons_swapFirst a' b' T)).comp
    ((hR (swapFirst r) _ (Fin.cons b' (Fin.cons a' T))).comp
      ((hU _ _ (hb.pair.relabel (swapOuter r)) (Fin.cons b' (Fin.cons a' T))).comp
        ((isShortDiscMap_cast hJ rfl (DiscTuple.cons_swapOuter (𝟙_ A) b' a' T)).comp
          ((hR (swapOuter r) _ (Fin.cons a' (Fin.cons b' (Fin.cons (𝟙_ A) T)))).comp
            (hS e b hb (Fin.cons a' (Fin.cons b' (Fin.cons (𝟙_ A) T))))
            fun b => .inr fun c _ => rfl) fun b => .inr fun c _ => rfl)
        (Fin.cases (.inr (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩))
          fun i => .inl le_rfl))
      fun b => .inr fun c _ => rfl) fun b => .inr fun c _ => rfl
  exact IsShortDiscMap.iso_unique h₁ h₂ (Fin.cases rfl (Fin.cases rfl fun i => rfl))

end Laws

end Canon.GluingPattern

end
