/-
Tree spheres read from another corner at their root.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeAppend
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeSphere
import Canon.Lemmas.StringNet.ExtendedRebase
import Canon.Lemmas.StringNet.RebaseTrans
import Canon.Lemmas.StringNet.TurnDress

/-!
# Tree spheres read from another corner at their root

When the tree at the root of a tree sphere is `p` followed by `q`, the first side of the 2-cell
may be moved behind `p`.  The decomposition is then a tree sphere of the shape `q` followed by
`p`, and the evaluation is turned around.

## Main results

* `IsTreeSphere.turn`: the tree sphere.
* `evalTree_turn`: the evaluation.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base base' : F → D}
  {Y : F → Option (Center C)} {f₀ : F} {p q : TreeShape}

/-- The word of a closed branch returns to the vertex at which it starts. -/
theorem vert_last_of_paired : ∀ (T : TreeShape) (i : D),
    T.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip i →
    (∀ x ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) i, walk M (M.flip x) = [M.flip x]) →
      M.vert (T.last (⇑(M.rot⁻¹ * M.flip)) i) = M.vert i
  | nil, _, _, _ => rfl
  | leaf r, i, hp, hd => by
    have h₁ := hd i List.mem_cons_self
    have hmem : (M.rot⁻¹ * M.flip) (M.flip i) ∈ walk M (M.flip i) :=
      (mem_walk_iff M _ _).2 ((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
    rw [h₁, List.mem_singleton] at hmem
    have hi := vert_flip_eq_vert_next M (M.flip i)
    rw [hmem, M.flip_flip] at hi
    exact (vert_last_of_paired r _ hp fun x hx => hd x (List.mem_cons_of_mem _ hx)).trans
      ((vert_flip_eq_vert_next M i).symm.trans hi.symm)
  | spike a r, i, hp, hd => by
    refine (vert_last_of_paired r _ hp.2.1 fun x hx => hd x (List.mem_append_right _ hx)).trans ?_
    have h := vert_flip_eq_vert_next M (a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) i))
    conv_lhs at h => rw [hp.2.2, M.flip_flip]
    exact h.symm

namespace IsTreeSphere

/-- The first side of a disc of a leaf is the only one. -/
theorem base_eq_of_leaf (h : IsTreeSphere M base Y f₀ (p.append q))
    (hb' : ∀ f, M.face (base' f) = f) {f : F} (hf : f ≠ f₀) : base f = base' f := by
  obtain ⟨i, hi, rfl⟩ := h.covered f hf
  have h₁ := h.disc i hi
  have e₁ := (mem_walk_iff M (base (M.face (M.flip i))) (base (M.face (M.flip i)))).2 rfl
  have e₂ := (mem_walk_iff M (base (M.face (M.flip i))) (base' (M.face (M.flip i)))).2
    ((hb' _).trans (h.face_base _).symm)
  rw [h₁, List.mem_singleton] at e₁ e₂
  rw [e₁, e₂]

/-- Behind the word of `q` the word of `p` begins again. -/
theorem last_last (h : IsTreeSphere M base Y f₀ (p.append q)) :
    q.last (⇑(M.rot⁻¹ * M.flip)) (p.last (⇑(M.rot⁻¹ * M.flip)) (base f₀)) = base f₀ := by
  rw [← last_append]
  refine ((p.append q).iterate_len (⇑(M.rot⁻¹ * M.flip)) 0 (base f₀)).symm.trans ?_
  rw [← h.period, Function.iterate_minimalPeriod]

/-- **The tree sphere read from the corner behind `p`.** -/
theorem turn (h : IsTreeSphere M base Y f₀ (p.append q)) (hb' : ∀ f, M.face (base' f) = f)
    (hj : base' f₀ = p.last (⇑(M.rot⁻¹ * M.flip)) (base f₀)) :
    IsTreeSphere M base' Y f₀ (q.append p) := by
  obtain ⟨hp, hq⟩ := (paired_append _ M.flip p q _).1 h.paired
  have hmem : ∀ i, i ∈ (q.append p).leaves (⇑(M.rot⁻¹ * M.flip)) (base' f₀) ↔
      i ∈ (p.append q).leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀) := fun i => by
    rw [hj, leaves_append, leaves_append, h.last_last, List.mem_append, List.mem_append, or_comm]
  have hperm : List.Perm ((q.append p).spikes (⇑(M.rot⁻¹ * M.flip)) (base' f₀))
      ((p.append q).spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀)) := by
    rw [hj, spikes_append, spikes_append, h.last_last]
    exact List.perm_append_comm
  have hvert : M.vert (base' f₀) = M.vert (base f₀) := by
    rw [hj]
    refine vert_last_of_paired p _ hp fun x hx => ?_
    have hx' : x ∈ (p.append q).leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀) := by
      rw [leaves_append]
      exact List.mem_append_left _ hx
    have h₁ := h.disc x hx'
    have e := (mem_walk_iff M _ (base (M.face (M.flip x)))).2
      (rfl : M.face (base (M.face (M.flip x))) = _)
    rw [h₁, List.mem_singleton] at e
    rwa [e] at h₁
  refine ⟨hb', h.ordinary, ?_, (paired_append _ M.flip q p _).2 ⟨hj ▸ hq, ?_⟩, fun i hi => ?_,
    fun f hf => ?_, (hperm.map _).nodup_iff.2 h.nodup_far, fun x => ?_⟩
  · rw [hj, show p.last (⇑(M.rot⁻¹ * M.flip)) (base f₀) = _ from
      (p.iterate_len (⇑(M.rot⁻¹ * M.flip)) 0 _).symm, Function.minimalPeriod_apply_iterate
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _), h.period, len_append, len_append,
      p.len_eq_add, q.len_eq_add (p.len 0), Nat.add_comm]
  · rw [hj, h.last_last]
    exact hp
  · rw [← h.base_eq_of_leaf hb' (h.face_flip_ne ((hmem i).1 hi))]
    exact h.disc i ((hmem i).1 hi)
  · obtain ⟨i, hi, e⟩ := h.covered f hf
    exact ⟨i, (hmem i).2 hi, e⟩
  · rw [(hperm.map _).mem_iff, h.far_iff x, hvert]

end IsTreeSphere

/-- Other first sides do nothing to the vertex in a cell whose first side is kept. -/
theorem discTurn_eq_comp [RightRigidCategory C] [PivotalCategoryB C] (A : D → C) {d d' : D}
    (e : d = d') (h : M.face d = M.face d') (y : Option (Center C)) (hy : y ≠ none → d = d')
    (ψ : discSource y ⟶ listObj A (walk M d)) :
    discTurn M A h y hy ψ = ψ ≫ eqToHom (congrArg (fun x => listObj A (walk M x)) e) := by
  subst e
  cases y with
  | none => exact (turnWalk_self A h ψ).trans (Category.comp_id _).symm
  | some y => rfl

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] {o : Orientation M}

/-- **The evaluation read from the corner behind `p`.** -/
theorem evalTree_turn (h : IsTreeSphere M base Y f₀ (p.append q))
    (h' : IsTreeSphere M base' Y f₀ (q.append p))
    (hb : ∀ f, M.face (base f) = M.face (base' f)) (hY : ∀ f, Y f ≠ none → base f = base' f)
    (hj : base' f₀ = p.last (⇑(M.rot⁻¹ * M.flip)) (base f₀)) (hq : q.len 0 ≠ 0)
    (hi : q.last (⇑(M.rot⁻¹ * M.flip)) (base' f₀) = base f₀)
    (x : extendedSpace k C M o base Y) :
    let s := ⇑(M.rot⁻¹ * M.flip)
    let z := fun i => treeColour (Y (M.face (M.flip i)))
    evalTree k o h' (extendedRebase k o hb hY x) ≫
        (appendIso s z q p (base' f₀)).hom.f ≫
          eqToHom (congrArg (fun i => (q.block s z (base' f₀)).1 ⊗ (p.block s z i).1) hi) =
      turnEquiv (p.block s z (base f₀)).1 (q.block s z (base' f₀)).1
        (evalTree k o h x ≫ (appendIso s z p q (base f₀)).hom.f ≫
          eqToHom (congrArg (fun i => (p.block s z (base f₀)).1 ⊗ (q.block s z i).1) hj.symm)) := by
  intro s z
  classical
  refine LinearMap.congr_fun
    (f := Linear.rightComp k _ ((appendIso s z q p (base' f₀)).hom.f ≫ eqToHom _) ∘ₗ
      evalTree k o h' ∘ₗ (extendedRebase k o hb hY).toLinearMap)
    (g := LinearMap.mk (AddHom.mk (fun y => turnEquiv (p.block s z (base f₀)).1
        (q.block s z (base' f₀)).1 (evalTree k o h y ≫ (appendIso s z p q (base f₀)).hom.f ≫
          eqToHom (congrArg (fun i => (p.block s z (base f₀)).1 ⊗ (q.block s z i).1) hj.symm)))
      fun y y' => by simp only [map_add, Preadditive.add_comp, turnEquiv_add])
      fun c y => by simp only [map_smul, Linear.smul_comp, turnEquiv_smul, RingHom.id_apply])
    (extendedHom_ext fun X ψ => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedRebase_mk, evalTree_mk,
    Linear.rightComp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  set A := leg M o X
  set vv := leafMate M o base Y X ψ
  set e := pairTo o X
  have hleaf : ∀ i ∈ (q.append p).leaves s (base' f₀),
      leafMate M o base' Y X (fun f => discTurn M A (hb f) (Y f) (hY f) (ψ f)) i = vv i := by
    intro i hi'
    have key : ∀ {d d' : D} (ed : d = d') (g : discSource (Y (M.face (M.flip i))) ⟶
        listObj A (walk M d)),
        (g ≫ eqToHom (congrArg (fun x => listObj A (walk M x)) ed)) ≫
          sideTo A (M.flip i) (walk M d') = g ≫ sideTo A (M.flip i) (walk M d) := by
      intro d d' ed g
      subst ed
      simp
    have hne := h'.face_flip_ne hi'
    refine congrArg (mateThrough (yd := (discSource (Y (M.face (M.flip i))))ᘁ) _) ?_
    exact (congrArg (· ≫ _) (discTurn_eq_comp A (h.base_eq_of_leaf h'.face_base hne) _ _ _ _)).trans
      (key (h.base_eq_of_leaf h'.face_base hne) _)
  set i₀ := base f₀
  set j₀ := base' f₀
  set L₁ := List.iterate s i₀ (p.len 0)
  set L₂ := List.iterate s j₀ (q.len 0)
  let Vp : listObj A L₁ ⟶ (p.block s z i₀).1 :=
    p.value s z vv e 0 i₀ (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom
  let Vq : listObj A L₂ ⟶ (q.block s z j₀).1 :=
    q.value s z vv e 0 j₀ (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom
  have hsp : s^[p.len 0] i₀ = j₀ := (p.iterate_len s 0 i₀).trans hj.symm
  have hsq : s^[q.len 0] j₀ = i₀ := (q.iterate_len s 0 j₀).trans hi
  have hn : Function.minimalPeriod s i₀ = p.len 0 + q.len 0 :=
    h.period.trans ((len_append p q 0).trans (p.len_eq_add _))
  have e₁ : walk M i₀ = L₁ ++ L₂ := by
    rw [walk, hn, List.iterate_add, hsp]
  have e₂ : walk M j₀ = L₂ ++ L₁ := by
    rw [h'.word_eq, len_append, q.len_eq_add, List.iterate_add, hsq]
  obtain ⟨χ, hχ⟩ : ∃ χ, eqToHom (congrArg discSource h.ordinary).symm ≫ ψ f₀ = χ := ⟨_, rfl⟩
  have hχ' : eqToHom (congrArg discSource h'.ordinary).symm ≫
      discTurn M A (hb f₀) (Y f₀) (hY f₀) (ψ f₀) = turnList A L₁ L₂ e₁ e₂ χ := by
    have key : ∀ (y : Option (Center C)) (hy : y = none) (hy' : y ≠ none → base f₀ = base' f₀)
        (g : discSource y ⟶ listObj A (walk M (base f₀))),
        eqToHom (congrArg discSource hy).symm ≫ discTurn M A (hb f₀) y hy' g =
          turnWalk M A (hb f₀) (eqToHom (congrArg discSource hy).symm ≫ g) := by
      intro y hy hy' g
      subst hy
      exact (Category.id_comp _).trans (congrArg _ (Category.id_comp g).symm)
    refine (key _ h'.ordinary _ _).trans ((congrArg (turnWalk M A (hb f₀)) hχ).trans ?_)
    exact Equiv.congr_fun (turnWalk_eq (A := A) _ hn (by omega) hsp rfl (by
      rw [Nat.add_sub_cancel_left]) e₁ e₂) χ
  have hr : ∀ {i i' : D} (hii : i = i') {W : Center C}
      (f : ∀ i, listObj A (List.iterate s i (p.len 0)) ⟶ (p.block s z i).1) {P : C}
      (g : listObj A L₂ ⟶ W.1) (hl : walk M j₀ = L₂ ++ List.iterate s i (p.len 0))
      (hl' : walk M j₀ = L₂ ++ List.iterate s i' (p.len 0)) (χ' : P ⟶ listObj A (walk M j₀)),
      (χ' ≫ (castIso A hl).hom ≫ (appIso A _ _).hom ≫ (g ⊗ₘ f i)) ≫
          eqToHom (congrArg (fun i => W.1 ⊗ (p.block s z i).1) hii) =
        χ' ≫ (castIso A hl').hom ≫ (appIso A _ _).hom ≫ (g ⊗ₘ f i') := by
    rintro i _ rfl W f P g hl hl' χ'
    simp
  have hl₁ : ∀ {i i' : D} (hii : i = i') {W : Center C}
      (f : ∀ i, listObj A (List.iterate s i (q.len 0)) ⟶ (q.block s z i).1) {P : C}
      (g : listObj A L₁ ⟶ W.1) (hl : walk M i₀ = L₁ ++ List.iterate s i (q.len 0))
      (hl' : walk M i₀ = L₁ ++ List.iterate s i' (q.len 0)) (χ' : P ⟶ listObj A (walk M i₀)),
      (χ' ≫ (castIso A hl).hom ≫ (appIso A _ _).hom ≫ (g ⊗ₘ f i)) ≫
          eqToHom (congrArg (fun i => W.1 ⊗ (q.block s z i).1) hii) =
        χ' ≫ (castIso A hl').hom ≫ (appIso A _ _).hom ≫ (g ⊗ₘ f i') := by
    rintro i _ rfl W f P g hl hl' χ'
    simp
  have hcl : ∀ (T T' : TreeShape) (i : D) {K : List D} (hK : K = List.iterate s i
        ((T.append T').len 0))
      (hl : K = List.iterate s i (T.len 0) ++ List.iterate s (T.last s i) (T'.len 0)) {P : C}
      (χ' : P ⟶ listObj A K),
      (χ' ≫ eqToHom (congrArg (listObj A) hK) ≫
          (T.append T').value s z vv e 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          (appendIso s z T T' i).hom.f =
        χ' ≫ (castIso A hl).hom ≫ (appIso A _ _).hom ≫
          ((T.value s z vv e 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ
            (T'.value s z vv e 0 (T.last s i) (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom)) := by
    intro T T' i K hK hl P χ'
    subst hK
    rw [value_append_shape_closed s z vv e T T' i hl]
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    refine congrArg (χ' ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (congrArg (fun m => m.f) (appendIso s z T T' i).inv_hom_id)).trans (Category.comp_id _))
  have hglue : ∀ {P₀ P P' Q R S : C} (a : P₀ ⟶ P) (b : P ⟶ P') (c : P' ⟶ Q) (d : Q ⟶ R)
      (g : R ⟶ S) {a' : P₀ ⟶ P'} {r : P₀ ⟶ R}, a ≫ b = a' → (a' ≫ c) ≫ d = r →
        (a ≫ b ≫ c) ≫ d ≫ g = r ≫ g := by
    intro P₀ P P' Q R S a b c d g a' r h₁ h₂
    subst h₁ h₂
    simp
  have hlhs : evalGraph o h' X (fun f => discTurn M A (hb f) (Y f) (hY f) (ψ f)) ≫
      (appendIso s z q p j₀).hom.f ≫ eqToHom (congrArg (fun i => (q.block s z j₀).1 ⊗
        (p.block s z i).1) hi) =
      turnList A L₁ L₂ e₁ e₂ χ ≫ (castIso A e₂).hom ≫ (appIso A _ _).hom ≫ (Vq ⊗ₘ Vp) := by
    have hl : walk M j₀ = L₂ ++ List.iterate s (q.last s j₀) (p.len 0) := by rw [hi]; exact e₂
    unfold evalGraph wordValue
    refine (congrArg (fun m => (_ ≫ _ ≫ eqToHom _ ≫ m ≫ _) ≫ _) (TreeShape.value_congr s z e
      (q.append p) 0 j₀ (v' := vv) hleaf _)).trans ?_
    refine (hglue _ _ _ _ _ hχ' (hcl q p j₀ h'.word_eq hl _)).trans ?_
    exact (hr (W := q.block s z j₀) hi (fun i => p.value s z vv e 0 i
      (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) Vq hl e₂ (turnList A L₁ L₂ e₁ e₂ χ))
  have hrhs : evalGraph o h X ψ ≫ (appendIso s z p q i₀).hom.f ≫
      eqToHom (congrArg (fun i => (p.block s z i₀).1 ⊗ (q.block s z i).1) hj.symm) =
      χ ≫ (castIso A e₁).hom ≫ (appIso A _ _).hom ≫ (Vp ⊗ₘ Vq) := by
    have hl : walk M i₀ = L₁ ++ List.iterate s (p.last s i₀) (q.len 0) := by rw [← hj]; exact e₁
    unfold evalGraph wordValue
    refine (hglue _ _ _ _ _ hχ (hcl p q i₀ h.word_eq hl _)).trans ?_
    exact (hl₁ (W := p.block s z i₀) hj.symm (fun i => q.value s z vv e 0 i
      (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) Vp hl e₁ χ)
  refine Eq.trans ?_ (congrArg (turnEquiv _ _) hrhs).symm
  refine (congrArg (· ≫ _) (evalTree_mk k o h' X _)).trans (hlhs.trans ?_)
  have key : ∀ {P Q : C} (fp : listObj A L₁ ⟶ P) (fq : listObj A L₂ ⟶ Q)
      (χ : 𝟙_ C ⟶ listObj A (walk M i₀)), turnList A L₁ L₂ e₁ e₂ χ ≫
        (castIso A e₂).hom ≫ (appIso A L₂ L₁).hom ≫ (fq ⊗ₘ fp) =
        turnEquiv P Q (χ ≫ (castIso A e₁).hom ≫ (appIso A L₁ L₂).hom ≫ (fp ⊗ₘ fq)) := by
    intro P Q fp fq χ
    rw [turnList_apply, show χ ≫ (castIso A e₁).hom ≫ (appIso A L₁ L₂).hom ≫ (fp ⊗ₘ fq) =
      (χ ≫ (castIso A e₁).hom ≫ (appIso A L₁ L₂).hom) ≫ (fp ⊗ₘ fq) by simp,
      turnEquiv_comp_tensorHom]
    simp
  exact key Vp Vq χ

end ShortProofs.TuraevViroExtended
