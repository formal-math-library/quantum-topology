/-
Cells at a point whose degree moves no summand, as matrices.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreNormalForm
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.Basic

/-!
# Cells at a point that moves no summand

When both 1-morphisms past the point of `x` fix every summand, a cell over `f` at the point of
`x` is a square matrix on the basis of `f`.  Compatibility with a 2-morphism is a
commutation of matrices, and the cell over a composite of diagonal cells is diagonal.

## Main definitions

* `FarTopology.Fusion.Detection.cellMat`: the matrix.

## Main results

* `FarTopology.Fusion.Detection.sum_cellMat`: the commutation.
* `FarTopology.Fusion.Detection.cellMat_compCell`, `cellMat_tensorCell`: composites and tensor
  products.
* `FarTopology.Fusion.Detection.exists_eq_of_legsComm`: diagonal cells that agree.
-/

universe z u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Detection

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {x : G} {a a' a'' : GradedTwoVect k G}

/-- A 1-morphism past the point of `x` with one basis vector from each summand to the same
summand. -/
structure Fixes (x : G) {a : GradedTwoVect k G}
    (l : (tensorAssociator k G).tensorObj a (point x) ⟶
      (tensorAssociator k G).tensorObj (point x) a) : Prop where
  /-- One basis vector starts at each summand. -/
  bijective : Function.Bijective l.src
  /-- It ends at the summand at which it starts. -/
  tgt_eq (v : l.basis) : l.tgt v = ((), (l.src v).1)

/-- The component at a point whose degree moves no summand fixes them. -/
theorem fixes_appHom {h : TwoHalfBraiding (monoidal ω hω) a}
    (hp : ∀ i, TwistedCentre.perm h x i = i) : Fixes x (TwistedCentre.appHom h (point x)) :=
  ⟨(TwistedCentre.bijective_app h (point x)).1, fun v => (TwistedCentre.app_tgt h _ v).trans
    (Prod.ext rfl (hp _))⟩

variable {l : (tensorAssociator k G).tensorObj a (point x) ⟶
    (tensorAssociator k G).tensorObj (point x) a}
  {l' : (tensorAssociator k G).tensorObj a' (point x) ⟶
    (tensorAssociator k G).tensorObj (point x) a'}

/-- The basis vector from a summand. -/
def Fixes.vector (hl : Fixes x l) (i : a.ι) : l.basis :=
  (Equiv.ofBijective l.src hl.bijective).symm (i, ())

/-- The vector from a summand starts there. -/
theorem Fixes.src_vector (hl : Fixes x l) (i : a.ι) : l.src (hl.vector i) = (i, ()) :=
  (Equiv.ofBijective l.src hl.bijective).apply_symm_apply _

/-- The basis on the source side of a cell over `f` at a fixed point is that of `f`. -/
def srcEquiv (hl' : Fixes x l') (f : a ⟶ a') :
    ((tensorAssociator k G).tensorHom f (𝟙 (point x)) ≫ l').basis ≃ f.basis where
  toFun p := p.fst.1
  invFun b := Meet.mk (b, ()) (hl'.vector (f.tgt b)) (hl'.src_vector _).symm
  left_inv p := Meet.ext rfl
    ((Equiv.ofBijective l'.src hl'.bijective).symm_apply_eq.2 p.meet)
  right_inv _ := rfl

/-- The basis on the target side of a cell over `f` at a fixed point is that of `f`. -/
def tgtEquiv (hl : Fixes x l) (f : a ⟶ a') :
    (l ≫ (tensorAssociator k G).tensorHom (𝟙 (point x)) f).basis ≃ f.basis where
  toFun p := p.snd.2
  invFun b := Meet.mk (hl.vector (f.src b)) ((), b) (by rw [hl.tgt_eq, hl.src_vector]; rfl)
  left_inv p := by
    refine Meet.ext ((Equiv.ofBijective l.src hl.bijective).symm_apply_eq.2 ?_) rfl
    have hm := p.meet
    rw [hl.tgt_eq] at hm
    exact Prod.ext (congrArg Prod.snd hm).symm rfl
  right_inv _ := rfl

variable (hl : Fixes x l) (hl' : Fixes x l')

/-- The matrix of a cell at a fixed point. -/
def cellMat {f : a ⟶ a'}
    (γ : (tensorAssociator k G).tensorHom f (𝟙 (point x)) ≫ l' ≅
      l ≫ (tensorAssociator k G).tensorHom (𝟙 (point x)) f) (b c : f.basis) : k :=
  γ.hom.mat ((srcEquiv hl' f).symm b) ((tgtEquiv hl f).symm c)

/-- A matrix tensored with a point on the right and whiskered, in these bases. -/
theorem mat_srcEquiv {f g : a ⟶ a'} (θ : f ⟶ g) (b : f.basis) (r : g.basis) :
    ((tensor₂ θ (𝟙 (𝟙 (point x : GradedTwoVect k G))) :
        (tensorAssociator k G).tensorHom f (𝟙 (point x)) ⟶
          (tensorAssociator k G).tensorHom g (𝟙 (point x))) ▷
      l').mat ((srcEquiv hl' f).symm b)
        ((srcEquiv hl' g).symm r) = θ.mat b r := by
  rw [whiskerRight_mat]
  split_ifs with hs
  · change θ.mat b r * Hom₂.mat (𝟙 (𝟙 (point x : GradedTwoVect k G))) () () = _
    rw [id_mat, if_pos rfl, mul_one]
  · refine (θ.mat_eq_zero b r fun e => hs ?_).symm
    change hl'.vector (f.tgt b) = hl'.vector (g.tgt r)
    rw [e.2]

/-- A matrix tensored with a point on the left and whiskered, in these bases. -/
theorem mat_tgtEquiv {f g : a ⟶ a'} (θ : f ⟶ g) (b : f.basis) (r : g.basis) :
    (l ◁
      (tensor₂ (𝟙 (𝟙 (point x : GradedTwoVect k G))) θ :
        (tensorAssociator k G).tensorHom (𝟙 (point x)) f ⟶
          (tensorAssociator k G).tensorHom (𝟙 (point x)) g)).mat ((tgtEquiv hl f).symm b)
        ((tgtEquiv hl g).symm r) = θ.mat b r := by
  rw [whiskerLeft_mat]
  split_ifs with hs
  · change Hom₂.mat (𝟙 (𝟙 (point x : GradedTwoVect k G))) () () * θ.mat b r = _
    rw [id_mat, if_pos rfl, one_mul]
  · refine (θ.mat_eq_zero b r fun e => hs ?_).symm
    change hl.vector (f.src b) = hl.vector (g.src r)
    rw [e.1]

/-- A 2-morphism commuting with two cells commutes with their matrices. -/
theorem sum_cellMat {f g : a ⟶ a'}
    {γ : (tensorAssociator k G).tensorHom f (𝟙 (point x)) ≫ l' ≅
      l ≫ (tensorAssociator k G).tensorHom (𝟙 (point x)) f}
    {δ : (tensorAssociator k G).tensorHom g (𝟙 (point x)) ≫ l' ≅
      l ≫ (tensorAssociator k G).tensorHom (𝟙 (point x)) g}
    {θ : f ⟶ g}
    (hθ : LegsComm γ δ (tensor₂ θ (𝟙 (𝟙 (point x))))
      (tensor₂ (𝟙 (𝟙 (point x))) θ))
    (b : f.basis) (c : g.basis) :
    ∑ r, θ.mat b r * cellMat hl hl' δ r c = ∑ r, cellMat hl hl' γ b r * θ.mat r c := by
  have e := congrArg (fun m => Hom₂.mat m ((srcEquiv hl' f).symm b) ((tgtEquiv hl g).symm c)) hθ
  simp only [comp_mat] at e
  refine Eq.trans ?_ (e.trans ?_)
  · refine Fintype.sum_equiv (srcEquiv hl' g).symm _ _ fun r => ?_
    rw [mat_srcEquiv]
    rfl
  · refine Fintype.sum_equiv (tgtEquiv hl f) _ _ fun r => ?_
    obtain ⟨r', rfl⟩ := (tgtEquiv hl f).symm.surjective r
    rw [Equiv.apply_symm_apply, mat_tgtEquiv]
    rfl

/-- A cell with diagonal matrix only relabels and scales. -/
theorem hom_eq_monoHom {f : a ⟶ a'}
    {γ : (tensorAssociator k G).tensorHom f (𝟙 (point x)) ≫ l' ≅
      l ≫ (tensorAssociator k G).tensorHom (𝟙 (point x)) f}
    {v : f.basis → k} (hv : ∀ b c, cellMat hl hl' γ b c = if b = c then v b else 0) :
    ∃ hs ht, γ.hom = monoHom ((srcEquiv hl' f).trans (tgtEquiv hl f).symm)
      (fun p => v (srcEquiv hl' f p)) hs ht := by
  refine ⟨fun p => ?_, fun p => ?_, hom₂_ext fun p q => ?_⟩
  · obtain ⟨b, rfl⟩ := (srcEquiv hl' f).symm.surjective p
    change l.src _ = (f.src b, ())
    exact hl.src_vector _
  · obtain ⟨b, rfl⟩ := (srcEquiv hl' f).symm.surjective p
    change ((), f.tgt b) = l'.tgt _
    have hz : (a'.deg (f.tgt b)) = a.deg (f.src b) := f.deg_tgt b
    obtain ⟨r, hr⟩ : ∃ r, γ.hom.mat ((srcEquiv hl' f).symm b) r ≠ 0 := by
      refine ⟨(tgtEquiv hl f).symm b, ?_⟩
      change cellMat hl hl' γ b b ≠ 0
      intro h0
      have h1 : (γ.hom ≫ γ.inv).mat ((srcEquiv hl' f).symm b) ((srcEquiv hl' f).symm b) = 1 :=
          by
        rw [γ.hom_inv_id, id_mat, if_pos rfl]
      rw [comp_mat, Finset.sum_eq_zero fun r _ => ?_] at h1
      · exact zero_ne_one h1
      · obtain ⟨c, rfl⟩ := (tgtEquiv hl f).symm.surjective r
        have hc := hv b c
        rw [hv b b, if_pos rfl] at h0
        rw [show γ.hom.mat ((srcEquiv hl' f).symm b) ((tgtEquiv hl f).symm c) =
          cellMat hl hl' γ b c from rfl, hc, h0]
        simp
    obtain ⟨c, rfl⟩ := (tgtEquiv hl f).symm.surjective r
    obtain ⟨-, ht⟩ := γ.hom.ends hr
    have hbc : c = b := by
      by_contra hne
      apply hr
      change cellMat hl hl' γ b c = 0
      rw [hv, if_neg fun e => hne e.symm]
    subst hbc
    exact ht.symm
  · obtain ⟨b, rfl⟩ := (srcEquiv hl' f).symm.surjective p
    obtain ⟨c, rfl⟩ := (tgtEquiv hl f).symm.surjective q
    change cellMat hl hl' γ b c = ite _ _ _
    simp only [hv, Equiv.trans_apply, Equiv.apply_symm_apply, (tgtEquiv hl f).symm.injective.eq_iff]

/-- The cell over a composite of diagonal cells is diagonal. -/
theorem cellMat_compCell {A : BraidFamily (tensorAssociator k G) a}
    {A' : BraidFamily (tensorAssociator k G) a'} {A'' : BraidFamily (tensorAssociator k G) a''}
    (hA : Fixes x (A (point x))) (hA' : Fixes x (A' (point x))) (hA'' : Fixes x (A'' (point x)))
    {f : a ⟶ a'} {g : a' ⟶ a''} (γ : CellOver (tensorAssociator k G) A A' f)
    (δ : CellOver (tensorAssociator k G) A' A'' g) {v : f.basis → k} {w : g.basis → k}
    (hv : ∀ b c, cellMat hA hA' (γ (point x)) b c = if b = c then v b else 0)
    (hw : ∀ b c, cellMat hA' hA'' (δ (point x)) b c = if b = c then w b else 0)
    (p q : (f ≫ g).basis) :
    cellMat hA hA'' (compCell γ δ (point x)) p q = if p = q then v p.fst * w p.snd else 0 := by
  obtain ⟨hs, ht, hγ⟩ := hom_eq_monoHom hA hA' hv
  obtain ⟨hs', ht', hδ⟩ := hom_eq_monoHom hA' hA'' hw
  change (compCell γ δ (point x)).hom.mat _ _ = _
  simp only [compCell, HigherFusion.rightComp_eq, HigherFusion.leftComp_eq, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorHomIso_hom, tensorHomIso_inv, Iso.refl_hom, Iso.refl_inv, id_eq_monoHom, tensorator_eq,
    monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, hγ, hδ,
    whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
  change ite _ _ _ = _
  refine ite_congr (propext ?_) (fun hpq => ?_) (fun _ => rfl)
  · constructor
    · intro e
      have := congrArg (tgtEquiv hA (f ≫ g)) e
      rw [Equiv.apply_symm_apply] at this
      exact this
    · rintro rfl
      rfl
  · simp
    exact mul_comm _ _

/-- A cell that scales each summand has a diagonal matrix. -/
theorem cellMat_of_scalesBy {f : a ⟶ a'} (hf : Function.Injective f.src)
    {γ : (tensorAssociator k G).tensorHom f (𝟙 (point x)) ≫ l' ≅
      l ≫ (tensorAssociator k G).tensorHom (𝟙 (point x)) f}
    {w : ((tensorAssociator k G).tensorObj a (point x)).ι → k} (hw : ScalesBy γ.hom w)
    (b c : f.basis) :
    cellMat hl hl' γ b c = if b = c then w (f.src b, ()) else 0 := by
  obtain ⟨e, hs, ht, he⟩ := hw
  have hb : e ((srcEquiv hl' f).symm b) = (tgtEquiv hl f).symm b :=
    injective_src_comp hl.bijective.1
      (TwistedCentre.injective_src_tensor Function.injective_id hf)
      ((hs _).trans (hl.src_vector _).symm)
  rw [cellMat, he]
  change ite _ _ _ = _
  simp only [hb, (tgtEquiv hl f).symm.injective.eq_iff]
  rfl

/-- Diagonal cells that agree through an invertible 2-morphism have equal entries at each of its
nonzero entries, and every basis vector has one. -/
theorem exists_eq_of_legsComm {f g : a ⟶ a'}
    {γ : (tensorAssociator k G).tensorHom f (𝟙 (point x)) ≫ l' ≅
      l ≫ (tensorAssociator k G).tensorHom (𝟙 (point x)) f}
    {δ : (tensorAssociator k G).tensorHom g (𝟙 (point x)) ≫ l' ≅
      l ≫ (tensorAssociator k G).tensorHom (𝟙 (point x)) g}
    {v : f.basis → k} {w : g.basis → k}
    (hv : ∀ b c, cellMat hl hl' γ b c = if b = c then v b else 0)
    (hw : ∀ b c, cellMat hl hl' δ b c = if b = c then w b else 0) (θ : f ≅ g)
    (hθ : LegsComm γ δ (tensor₂ θ.hom (𝟙 (𝟙 (point x))))
      (tensor₂ (𝟙 (𝟙 (point x))) θ.hom))
    (b : f.basis) : ∃ c, SameEnds f g b c ∧ v b = w c := by
  obtain ⟨c, hc⟩ : ∃ c, θ.hom.mat b c ≠ 0 := by
    by_contra hne
    push Not at hne
    have h1 : (θ.hom ≫ θ.inv).mat b b = (1 : k) := by rw [θ.hom_inv_id, id_mat, if_pos rfl]
    rw [comp_mat, Finset.sum_eq_zero fun c _ => by rw [hne, zero_mul]] at h1
    exact zero_ne_one h1
  obtain ⟨h₁, h₂⟩ := θ.hom.ends hc
  refine ⟨c, ⟨h₁, h₂⟩, ?_⟩
  have h := sum_cellMat hl hl' hθ b c
  simp only [hv, hw, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at h
  rw [mul_comm (v b)] at h
  exact (mul_left_cancel₀ hc h).symm

omit [Field k] [Group G] in
/-- A composite of 1-morphisms with one basis vector from each summand has one from each. -/
theorem bijective_src_comp {A B C : GradedTwoVect k G} {f : A ⟶ B} {g : B ⟶ C}
    (hf : Function.Bijective f.src) (hg : Function.Bijective g.src) :
    Function.Bijective (f ≫ g).src :=
  ⟨injective_src_comp hf.1 hg.1, fun y => by
    obtain ⟨b, rfl⟩ := hf.2 y
    obtain ⟨c, hc⟩ := hg.2 (f.tgt b)
    exact ⟨Meet.mk b c hc.symm, rfl⟩⟩

/-- A composite half-braiding fixes summands when its factors do. -/
theorem fixes_tensorFamily {A : BraidFamily (tensorAssociator k G) a}
    {A' : BraidFamily (tensorAssociator k G) a'} (hA : Fixes x (A (point x)))
    (hA' : Fixes x (A' (point x))) : Fixes x (tensorFamily A A' (point x)) := by
  have hAm : Moves (A (point x)) fun p => ((), p.1) := hA.tgt_eq
  have hAm' : Moves (A' (point x)) fun p => ((), p.1) := hA'.tgt_eq
  refine ⟨bijective_src_comp Function.bijective_id (bijective_src_comp
    (Function.bijective_id.prodMap hA'.bijective) (bijective_src_comp Function.bijective_id
    (bijective_src_comp (hA.bijective.prodMap Function.bijective_id) Function.bijective_id))), ?_⟩
  exact (moves_assocApp a a' (point x) rfl).comp (((moves_id a).tensorHom hAm' rfl).comp
    ((moves_assocInvApp a (point x) a' rfl).comp
      ((hAm.tensorHom (moves_id a') rfl).comp (moves_assocApp (point x) a a' rfl))))

section AssocInv

variable {A B C A' B' C' : GradedTwoVect k G} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')

/-- The bijection of bases of a naturality square of the inverse associator. -/
def invAssocSquareEquiv :
    ((tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h) ≫
        (tensorAssociator k G).assocInvApp A' B' C').basis ≃
      ((tensorAssociator k G).assocInvApp A B C ≫
        (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f g) h).basis :=
  (isReindexing_assoc k G).symm.squareEquiv ((f ×ₘ g) ×ₘ h)

/-- The bijection keeps sources. -/
theorem invAssocSquareEquiv_src
    (p : ((tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h) ≫
        (tensorAssociator k G).assocInvApp A' B' C').basis) :
    ((tensorAssociator k G).assocInvApp A B C ≫
        (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f g) h).src
        (invAssocSquareEquiv f g h p) =
      ((tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h) ≫
        (tensorAssociator k G).assocInvApp A' B' C').src p :=
  rfl

/-- The bijection keeps targets. -/
theorem invAssocSquareEquiv_tgt
    (p : ((tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h) ≫
        (tensorAssociator k G).assocInvApp A' B' C').basis) :
    ((tensorAssociator k G).assocInvApp A B C ≫
        (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f g) h).tgt
        (invAssocSquareEquiv f g h p) =
      ((tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h) ≫
        (tensorAssociator k G).assocInvApp A' B' C').tgt p :=
  (isReindexing_assoc k G).symm.squareEquiv_tgt ((f ×ₘ g) ×ₘ h) p

/-- The naturality square of the inverse associator relabels bases. -/
theorem assocInvNat_hom : ((tensorAssociator k G).assocInvNat f g h).hom =
    monoHom (invAssocSquareEquiv f g h) (fun _ => 1) (invAssocSquareEquiv_src f g h)
      (invAssocSquareEquiv_tgt f g h) :=
  rfl

end AssocInv

/-- The cell over a tensor product of diagonal cells is diagonal. -/
theorem cellMat_tensorCell {c c' : GradedTwoVect k G} {A : BraidFamily (tensorAssociator k G) a}
    {A' : BraidFamily (tensorAssociator k G) a'} {B : BraidFamily (tensorAssociator k G) c}
    {B' : BraidFamily (tensorAssociator k G) c'} (hA : Fixes x (A (point x)))
    (hA' : Fixes x (A' (point x))) (hB : Fixes x (B (point x))) (hB' : Fixes x (B' (point x)))
    {f : a ⟶ a'} {g : c ⟶ c'} (γ : CellOver (tensorAssociator k G) A A' f)
    (δ : CellOver (tensorAssociator k G) B B' g) {v : f.basis → k} {w : g.basis → k}
    (hv : ∀ p q, cellMat hA hA' (γ (point x)) p q = if p = q then v p else 0)
    (hw : ∀ p q, cellMat hB hB' (δ (point x)) p q = if p = q then w p else 0)
    (p q : ((tensorAssociator k G).tensorHom f g).basis) :
    cellMat (fixes_tensorFamily hA hB) (fixes_tensorFamily hA' hB')
      (tensorCell γ δ (point x)) p q = if p = q then v p.1 * w p.2 else 0 := by
  obtain ⟨hs, ht, hγ⟩ := hom_eq_monoHom hA hA' hv
  obtain ⟨hs', ht', hδ⟩ := hom_eq_monoHom hB hB' hw
  change (tensorCell γ δ (point x)).hom.mat _ _ = _
  simp only [tensorCell, pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorHomIso_hom, tensorator_eq, assocNat_eq, assocInvNat_hom,
    monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, hγ, hδ,
    whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
  change ite _ _ _ = _
  refine ite_congr (propext ?_) (fun hpq => ?_) (fun _ => rfl)
  · constructor
    · intro e
      have := congrArg (tgtEquiv (fixes_tensorFamily hA hB)
        ((tensorAssociator k G).tensorHom f g)) e
      rw [Equiv.apply_symm_apply] at this
      exact this
    · rintro rfl
      apply (tgtEquiv (fixes_tensorFamily hA hB) ((tensorAssociator k G).tensorHom f g)).injective
      rw [Equiv.apply_symm_apply]
      rfl
  · simp
    exact mul_comm _ _

end FarTopology.Fusion.Detection

end
