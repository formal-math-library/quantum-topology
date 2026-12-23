import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Cocone
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.MotionPaths

/-!
# The slide between twice shifted cocones

Sliding the inner of two marked discs down beside the outer one and fusing the two is an isomorphism
of the twice shifted cocone with the one shifted by the tensor product of the labels: it is natural
in the labels and in isotopies of the family, and commutes with all operations on it.

## Main definitions

* `Canon.MarkedInterval.slideAt`: the slide at one family.
* `Canon.MarkedInterval.slideHom`: the slide, as an isomorphism of cocones.
-/

open CategoryTheory Limits MonoidalCategory


noncomputable section

namespace Canon

universe w v u vE uE uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}

namespace DiscCocone

variable (σ : DiscCocone k A E o) {r : ℕ}

/-- A splitting between moves commutes with transport along an isotopy split alike. -/
theorem transport_fuse_move {P : Equiv.Perm (Fin (r + 2))} {Q : Equiv.Perm (Fin (r + 1))}
    {eL eL' : DiscEmbeddings o (r + 2)} {eR eR' : DiscEmbeddings o (r + 1)}
    {XL XA : Fin (r + 2) → A} {XR : Fin (r + 1) → A} (p : Path eR eR') (q : Path eL eL')
    (h : ∀ t, q t = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.pair r).precomp
      ((DiscConfiguration.relabel Q).precomp (p t))))
    (he : eL = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.pair r).precomp
      ((DiscConfiguration.relabel Q).precomp eR)))
    (he' : eL' = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.pair r).precomp
      ((DiscConfiguration.relabel Q).precomp eR')))
    (hX : XL = XA ∘ P) (hXR : (DiscTuple.merge A r).obj XA = XR ∘ Q) :
    σ.value.transport q XL ≪≫ σ.move P he' hX ≪≫ DiscValue.fuseAt σ.fuse _ XA ≪≫
        σ.move Q rfl hXR =
      σ.move P he hX ≪≫ DiscValue.fuseAt σ.fuse _ XA ≪≫ σ.move Q rfl hXR ≪≫
        σ.value.transport p XR := by
  let p₁ := p.map (DiscConfiguration.relabel Q).precomp.continuous
  rw [← Iso.trans_assoc, σ.transport_move P (p₁.map (DiscConfiguration.pair r).precomp.continuous) q
    h he he' hX, Iso.trans_assoc, ← Iso.trans_assoc (σ.value.transport _ _),
    σ.transport_fuse p₁ _ fun _ => rfl, Iso.trans_assoc,
    σ.transport_move Q p p₁ (fun _ => rfl) rfl rfl hXR]

/-- Forgetting between moves commutes with transport along an isotopy forgotten alike. -/
theorem transport_unit_move {P : Equiv.Perm (Fin r)} {Q : Equiv.Perm (Fin (r + 1))}
    {eL eL' : DiscEmbeddings o r} {eR eR' : DiscEmbeddings o (r + 1)}
    {XL XA : Fin r → A} {XR : Fin (r + 1) → A} (p : Path eR eR') (q : Path eL eL')
    (h : ∀ t, q t = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.drop r).precomp
      ((DiscConfiguration.relabel Q).precomp (p t))))
    (he : eL = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.drop r).precomp
      ((DiscConfiguration.relabel Q).precomp eR)))
    (he' : eL' = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.drop r).precomp
      ((DiscConfiguration.relabel Q).precomp eR')))
    (hX : XL = XA ∘ P) (hXR : Fin.cons (𝟙_ A) XA = XR ∘ Q) :
    σ.value.transport q XL ≪≫ σ.move P he' hX ≪≫ DiscValue.unitAt σ.unit _ XA ≪≫
        σ.move Q rfl hXR =
      σ.move P he hX ≪≫ DiscValue.unitAt σ.unit _ XA ≪≫ σ.move Q rfl hXR ≪≫
        σ.value.transport p XR := by
  let p₁ := p.map (DiscConfiguration.relabel Q).precomp.continuous
  rw [← Iso.trans_assoc, σ.transport_move P (p₁.map (DiscConfiguration.drop r).precomp.continuous) q
    h he he' hX, Iso.trans_assoc, ← Iso.trans_assoc (σ.value.transport _ _),
    σ.transport_unit p₁ _ fun _ => rfl, Iso.trans_assoc,
    σ.transport_move Q p p₁ (fun _ => rfl) rfl rfl hXR]

/-- Moves outside those of an operation are absorbed. -/
theorem move_one_move {n m : ℕ} (o₁ : σ.Operation n m) {P₀ P : Equiv.Perm (Fin n)}
    {R R₀ : Equiv.Perm (Fin m)} {e₀ e₁ : DiscEmbeddings o n} {eA e₂ e₃ : DiscEmbeddings o m}
    {X₀ X₁ XA : Fin n → A} {X₂ X₃ : Fin m → A} (h₀ : e₀ = (DiscConfiguration.relabel P₀).precomp e₁)
    (h₀' : X₀ = X₁ ∘ P₀)
    (hP : e₁ = (DiscConfiguration.relabel P).precomp (o₁.config.precomp eA)) (hP' : X₁ = XA ∘ P)
    (hR : eA = (DiscConfiguration.relabel R).precomp e₂) (hR' : o₁.label XA = X₂ ∘ R)
    (h₃ : e₂ = (DiscConfiguration.relabel R₀).precomp e₃) (h₃' : X₂ = X₃ ∘ R₀) :
    ∃ he hX, σ.move P₀ h₀ h₀' ≪≫ (σ.move P hP hP' ≪≫ o₁.app eA XA ≪≫ σ.move R hR hR') ≪≫
        σ.move R₀ h₃ h₃' =
      o₁.one (eL := e₀) (eR := e₃) (XL := X₀) (XR := X₃) (P * P₀) (R₀ * R) he hX := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  simp only [Iso.trans_assoc]
  rw [σ.move_trans_assoc, σ.move_trans]
  exact o₁.eq_one _ _ _ _ _ _

/-- Two operations with no move after the second. -/
theorem eq_chain_left {n m p : ℕ} (o₁ : σ.Operation n m) (o₂ : σ.Operation m p)
    (P : Equiv.Perm (Fin n)) (Q : Equiv.Perm (Fin m)) {eL : DiscEmbeddings o n}
    {eA : DiscEmbeddings o m} {eB : DiscEmbeddings o p} {XL XA : Fin n → A} {XB : Fin m → A}
    (hP : eL = (DiscConfiguration.relabel P).precomp (o₁.config.precomp eA)) (hP' : XL = XA ∘ P)
    (hQ : eA = (DiscConfiguration.relabel Q).precomp (o₂.config.precomp eB))
    (hQ' : o₁.label XA = XB ∘ Q) :
    ∃ he hX, σ.move P hP hP' ≪≫ o₁.app eA XA ≪≫ σ.move Q hQ hQ' ≪≫ o₂.app eB XB =
      o₁.chain o₂ (eL := eL) (eR := eB) (XL := XL) (XR := o₂.label XB) P Q 1 he hX := by
  refine ⟨_, _, Eq.trans ?_ (o₁.eq_chain o₂ P Q 1 hP hP' hQ hQ'
    (DiscConfiguration.relabel_one_precomp _).symm rfl)⟩
  exact congrArg (fun g => σ.move P hP hP' ≪≫ o₁.app eA XA ≪≫ σ.move Q hQ hQ' ≪≫ g)
    ((congrArg (fun g => o₂.app eB XB ≪≫ g) (σ.move_one
      (DiscConfiguration.relabel_one_precomp _).symm rfl)).trans (Iso.trans_refl _)).symm

/-- Two operations with no move before the first. -/
theorem eq_chain_right {n m p : ℕ} (o₁ : σ.Operation n m) (o₂ : σ.Operation m p)
    (Q : Equiv.Perm (Fin m)) (R : Equiv.Perm (Fin p)) {eA : DiscEmbeddings o m}
    {eB eR : DiscEmbeddings o p} {XA : Fin n → A} {XB : Fin m → A} {XR : Fin p → A}
    (hQ : eA = (DiscConfiguration.relabel Q).precomp (o₂.config.precomp eB))
    (hQ' : o₁.label XA = XB ∘ Q)
    (hR : eB = (DiscConfiguration.relabel R).precomp eR) (hR' : o₂.label XB = XR ∘ R) :
    ∃ he hX, o₁.app eA XA ≪≫ σ.move Q hQ hQ' ≪≫ o₂.app eB XB ≪≫ σ.move R hR hR' =
      o₁.chain o₂ (eL := o₁.config.precomp eA) (eR := eR) (XL := XA) (XR := XR) 1 Q R he hX := by
  refine ⟨_, _, Eq.trans ?_ (o₁.eq_chain o₂ 1 Q R
    (DiscConfiguration.relabel_one_precomp _).symm rfl hQ hQ' hR hR')⟩
  exact ((congrArg (· ≪≫ _) (σ.move_one _ _)).trans (Iso.refl_trans _)).symm

omit [Preadditive E] in
theorem assoc_tail {P Q R T U : E} (m : P ≅ Q) (f : Q ≅ R) (n : R ≅ T) (g : T ≅ U) :
    (m ≪≫ f ≪≫ n) ≪≫ g = m ≪≫ f ≪≫ n ≪≫ g := by
  simp only [Iso.trans_assoc]

omit [Preadditive E] in
/-- Three commuting squares side by side. -/
theorem trans_square₃ {P P' Q Q' R R' T T' : E} {t : P ≅ P'} {m : P' ≅ Q'} {s : Q' ≅ R'}
    {f : R' ≅ T'}
    {m' : P ≅ Q} {s' : Q ≅ R} {f' : R ≅ T} {t₁ : Q ≅ Q'} {t₂ : R ≅ R'} {t₃ : T ≅ T'}
    (h₁ : t ≪≫ m = m' ≪≫ t₁) (h₂ : t₁ ≪≫ s = s' ≪≫ t₂) (h₃ : t₂ ≪≫ f = f' ≪≫ t₃) :
    t ≪≫ m ≪≫ s ≪≫ f = (m' ≪≫ s' ≪≫ f') ≪≫ t₃ := by
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc t m, h₁, Iso.trans_assoc, ← Iso.trans_assoc t₁ s, h₂, Iso.trans_assoc, h₃]

theorem transport_symm {e e' : DiscEmbeddings o r} (p : Path e e') (X : Fin r → A) :
    (σ.value.transport p X).symm = σ.value.transport p.symm X :=
  Iso.ext (σ.value.transport_inv p X)

end DiscCocone

namespace MarkedInterval

variable (I : MarkedInterval o) (σ : DiscCocone k A E o) {r : ℕ}

theorem join_join_eq (e : DiscEmbeddings o r) :
    I.join (r + 1) (I.join r e) = (DiscConfiguration.relabel (swapFirst r)).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp (I.join (r + 1) (I.join r e))) := by
  rw [← DiscConfiguration.relabel_mul_precomp,
    show swapFirst r * swapFirst r = 1 from Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)),
    DiscConfiguration.relabel_one_precomp]

/-- The disc of `a` slid down beside that of `b` and fused with it. -/
def slideAt (e : DiscEmbeddings o r) (a b : A) (X : Fin r → A) :
    σ.value.obj (I.join (r + 1) (I.join r e)) (Fin.cons b (Fin.cons a X)) ≅
      σ.value.obj (I.join r e) (Fin.cons (a ⊗ b) X) :=
  (DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons b (Fin.cons a X))).symm ≪≫
    σ.value.cast rfl (DiscTuple.cons_swapFirst a b X).symm ≪≫
    (σ.value.transport (I.motionAt e) _).symm ≪≫
    DiscValue.fuseAt σ.fuse _ (Fin.cons a (Fin.cons b X))

/-- The slide as a move, a transport and a fusion. -/
theorem slideAt_eq (e : DiscEmbeddings o r) (a b : A) (X : Fin r → A) :
    slideAt I σ e a b X =
      σ.move (swapFirst r) (join_join_eq I e) (DiscTuple.cons_swapFirst b a X) ≪≫
        σ.value.transport (I.motionAt e).symm _ ≪≫
          DiscValue.fuseAt σ.fuse _ (Fin.cons a (Fin.cons b X)) := by
  have hm : DiscValue.relabelAt (σ.relabel (swapFirst r)) (I.join (r + 1) (I.join r e))
      (Fin.cons b (Fin.cons a X)) = σ.move (swapFirst r) rfl rfl := (Iso.refl_trans _).symm
  rw [slideAt, σ.transport_symm, hm, ← Iso.trans_assoc]
  refine congrArg (· ≪≫ _) ?_
  rw [σ.move_symm (swapFirst r) rfl rfl (DiscConfiguration.relabel_symm_precomp _ _).symm
    (funext fun i => by simp), σ.cast_eq_move, σ.move_trans]
  exact σ.move_congr (Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))) _ _

/-- The slide is natural in all labels. -/
theorem slideAt_natural (e : DiscEmbeddings o r) {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b')
    {X X' : Fin r → A} (u : X ⟶ X')
    {w : (Fin.cons b (Fin.cons a X) : Fin (r + 2) → A) ⟶ Fin.cons b' (Fin.cons a' X')}
    (hw₀ : w 0 = g) (hw₁ : w (Fin.succ 0) = f) (hw : ∀ i : Fin r, w i.succ.succ = u i)
    {z : (Fin.cons (a ⊗ b) X : Fin (r + 1) → A) ⟶ Fin.cons (a' ⊗ b') X'}
    (hz₀ : z 0 = f ⊗ₘ g) (hz : ∀ i : Fin r, z i.succ = u i) :
    ((σ.value (r + 2)).obj ⟨I.join (r + 1) (I.join r e)⟩).map w ≫ (slideAt I σ e a' b' X').hom =
      (slideAt I σ e a b X).hom ≫ ((σ.value (r + 1)).obj ⟨I.join r e⟩).map z := by
  let w' : (Fin.cons a (Fin.cons b X) : Fin (r + 2) → A) ⟶ Fin.cons a' (Fin.cons b' X') :=
    Fin.cases f (Fin.cases g u)
  have hm : (DiscTuple.merge A r).map w' = z :=
    funext (Fin.cases hz₀.symm fun i => (hz i).symm)
  rw [slideAt_eq, slideAt_eq]
  refine (comp_square (σ.move_natural (swapFirst r) (join_join_eq I e) _
    (DiscTuple.cons_swapFirst b' a' X') w' w ?_) ?_).trans (Category.assoc _ _ _).symm
  · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · exact (Category.comp_id _).trans (hw₀.trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans (hw₁.trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((hw i).trans (Category.id_comp _).symm)
  refine (comp_square (((σ.value (r + 2)).map (X := ⟨_⟩) (Y := ⟨_⟩)
    (Path.Homotopic.Quotient.mk (I.motionAt e).symm)).naturality w') ?_).trans
      (Category.assoc _ _ _).symm
  exact (((σ.fuse r).hom.app ⟨I.join r e⟩).naturality w').trans
    (congrArg (_ ≫ ·) (congrArg _ hm))

/-- The slide commutes with isotopies of the family. -/
theorem transport_slideAt {e e' : DiscEmbeddings o r} (p : Path e e') (a b : A) (X : Fin r → A) :
    σ.value.transport ((p.map (I.join r).continuous).map (I.join (r + 1)).continuous)
        (Fin.cons b (Fin.cons a X)) ≪≫ slideAt I σ e' a b X =
      slideAt I σ e a b X ≪≫
        σ.value.transport (p.map (I.join r).continuous) (Fin.cons (a ⊗ b) X) := by
  have hmid : σ.value.transport (p.map ((DiscConfiguration.relabel (swapFirst r)).precomp.comp
        ((I.join (r + 1)).comp (I.join r))).continuous) (Fin.cons a (Fin.cons b X)) ≪≫
        σ.value.transport (I.motionAt e').symm _ =
      σ.value.transport (I.motionAt e).symm (Fin.cons a (Fin.cons b X)) ≪≫
        σ.value.transport (p.map ((DiscConfiguration.pair r).precomp.comp (I.join r)).continuous)
          _ := by
    have hp := Path.Homotopic.map_trans_evalAt (I.motionHomotopy r) p
    rw [I.motionHomotopy_evalAt, I.motionHomotopy_evalAt] at hp
    have h := σ.value.transport_homotopic hp (Fin.cons a (Fin.cons b X))
    rw [DiscValue.transport_trans, DiscValue.transport_trans] at h
    rw [← σ.transport_symm, ← σ.transport_symm]
    refine Iso.ext ?_
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h.symm
  rw [slideAt_eq, slideAt_eq]
  exact DiscCocone.trans_square₃
    (σ.transport_move (swapFirst r) _ _ (fun t => join_join_eq I (p t)) (join_join_eq I e) _ _)
    hmid (σ.transport_fuse (p.map (I.join r).continuous) _ (fun _ => rfl) _)

/-- The slide commutes with renumbering. -/
theorem relabel_slideAt (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) (a b : A)
    (X : Fin r → A) :
    DiscJoining.shiftRelabelAt I.toJoining (DiscJoining.shiftCocone I.toJoining σ b) a τ e X ≪≫
        slideAt I σ e a b X =
      slideAt I σ _ a b (X ∘ τ) ≪≫ DiscJoining.shiftRelabelAt I.toJoining σ (a ⊗ b) τ e X := by
  show ((DiscJoining.shiftValue I.toJoining σ b).cast _ _ ≪≫
      DiscValue.relabelAt (DiscJoining.shiftRelabel I.toJoining σ b (fixFirst τ)) _ _) ≪≫
    _ = _
  rw [DiscJoining.shiftValue_move, slideAt_eq, slideAt_eq]
  have hp : (DiscConfiguration.pair r).precomp
      (I.join r ((DiscConfiguration.relabel τ).precomp e)) =
        (DiscConfiguration.relabel (fixFirst (fixFirst τ))).precomp
          ((DiscConfiguration.pair r).precomp (I.join r e)) :=
    (congrArg _ (I.join_relabel τ e)).trans (DiscConfiguration.pair_relabel τ _).symm
  have hX : (Fin.cons a (Fin.cons b (X ∘ τ)) : Fin (r + 2) → A) =
      Fin.cons a (Fin.cons b X) ∘ fixFirst (fixFirst τ) :=
    (congrArg (fun W => (Fin.cons a W : Fin (r + 2) → A))
      (DiscTuple.cons_fixFirst A b τ X)).trans
      (DiscTuple.cons_fixFirst A a (fixFirst τ) _)
  have hperm : swapFirst r * fixFirst (fixFirst τ) = fixFirst (fixFirst τ) * swapFirst r :=
    Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  have hmid : (DiscConfiguration.relabel (swapFirst r)).precomp
      (I.join (r + 1) (I.join r ((DiscConfiguration.relabel τ).precomp e))) =
        (DiscConfiguration.relabel (fixFirst (fixFirst τ))).precomp
          ((DiscConfiguration.relabel (swapFirst r)).precomp (I.join (r + 1) (I.join r e))) := by
    rw [I.join_relabel, I.join_relabel, ← DiscConfiguration.relabel_mul_precomp,
      ← DiscConfiguration.relabel_mul_precomp, hperm]
  refine DiscCocone.trans_square₃ ?_ (σ.transport_move (fixFirst (fixFirst τ)) (I.motionAt e).symm _
    (fun t => I.motionAt_relabel τ e _) hmid hp hX).symm
    ((σ.fuseOperation_slides τ).move (I.join_relabel τ e) hX hp
      (DiscTuple.cons_fixFirst A (a ⊗ b) τ X))
  exact (σ.move_trans _ _ _ _ _ _).trans ((σ.move_congr hperm _ _).trans
    (σ.move_trans _ _ _ _ hmid hX).symm)

/-- The motion beside a split family, from its end. -/
theorem join_join_pair (e : DiscEmbeddings o (r + 1)) :
    (DiscConfiguration.relabel (swapFirst (r + 2))).precomp
        (I.join (r + 3) (I.join (r + 2) ((DiscConfiguration.pair r).precomp e))) =
      (DiscConfiguration.relabel (rotateThree (r + 1) * fixFirst (rotateThree r))).precomp
        ((DiscConfiguration.pair (r + 2)).precomp
          ((DiscConfiguration.relabel (rotateThree r)).precomp
          ((DiscConfiguration.relabel (swapFirst (r + 1))).precomp
            (I.join (r + 2) (I.join (r + 1) e))))) := by
  simpa only [Path.target] using I.motionAt_pair e 1

/-- The start of the motion beside a split family. -/
theorem pair_join_pair (e : DiscEmbeddings o (r + 1)) :
    (DiscConfiguration.pair (r + 2)).precomp
        (I.join (r + 2) ((DiscConfiguration.pair r).precomp e)) =
      (DiscConfiguration.relabel (rotateThree (r + 1) * fixFirst (rotateThree r))).precomp
        ((DiscConfiguration.pair (r + 2)).precomp
          ((DiscConfiguration.relabel (rotateThree r)).precomp
          ((DiscConfiguration.pair (r + 1)).precomp (I.join (r + 1) e)))) := by
  simpa only [Path.source] using I.motionAt_pair e 0

/-- The slide commutes with splitting. -/
theorem fuse_slideAt (e : DiscEmbeddings o (r + 1)) (a b : A) (X : Fin (r + 2) → A) :
    DiscJoining.shiftFuseAt I.toJoining (DiscJoining.shiftCocone I.toJoining σ b) a e X ≪≫
        slideAt I σ e a b ((DiscTuple.merge A r).obj X) =
      slideAt I σ _ a b X ≪≫ DiscJoining.shiftFuseAt I.toJoining σ (a ⊗ b) e X := by
  obtain ⟨c, d, T, rfl⟩ : ∃ c d T, X = Fin.cons c (Fin.cons d T) :=
    ⟨X 0, X 1, fun i => X i.succ.succ, funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))⟩
  let P := rotateThree (r + 1) * fixFirst (rotateThree r)
  let Q := rotateThree r
  let U := (DiscTuple.merge A r).obj (Fin.cons c (Fin.cons d T))
  have hl : ∀ x y : A, (Fin.cons x (Fin.cons y (Fin.cons c (Fin.cons d T))) : Fin (r + 4) → A) =
      Fin.cons c (Fin.cons d (Fin.cons x (Fin.cons y T))) ∘ P := fun x y =>
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
  have hr : ∀ x y : A,
      (DiscTuple.merge A (r + 2)).obj (Fin.cons c (Fin.cons d (Fin.cons x (Fin.cons y T)))) =
        (Fin.cons x (Fin.cons y U) : Fin (r + 3) → A) ∘ Q := fun x y =>
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
  let hd := I.join_relabel (swapFirst r) (I.join (r + 1) e)
  have hj : I.join (r + 3) (I.join (r + 2) ((DiscConfiguration.pair r).precomp e)) =
      (DiscConfiguration.relabel P).precomp ((DiscConfiguration.pair (r + 2)).precomp
        ((DiscConfiguration.relabel Q).precomp (I.join (r + 2) (I.join (r + 1) e)))) := by
    rw [I.join_pair, I.join_relabel, I.join_pair, hd, ← DiscConfiguration.relabel_mul_precomp,
      ← DiscConfiguration.relabel_mul_precomp,
      show fixFirst (swapFirst r) * swapFirst (r + 1) = Q from
        Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))]
  have h₀ : DiscJoining.shiftFuseAt I.toJoining (DiscJoining.shiftCocone I.toJoining σ b) a e
      (Fin.cons c (Fin.cons d T)) =
      σ.move P hj (hl b a) ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move Q rfl (hr b a) := by
    show ((DiscJoining.shiftValue I.toJoining σ b).cast _ _ ≪≫
        DiscValue.relabelAt (DiscJoining.shiftRelabel I.toJoining σ b _) _ _) ≪≫
        (σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _) ≪≫
        ((DiscJoining.shiftValue I.toJoining σ b).cast _ _ ≪≫
            DiscValue.relabelAt (DiscJoining.shiftRelabel I.toJoining σ b _) _ _) = _
    refine (congrArg₂ (fun f g => f ≪≫ _ ≪≫ g) (DiscJoining.shiftValue_move I.toJoining σ b _ _ _)
      (DiscJoining.shiftValue_move I.toJoining σ b _ _ _)).trans ?_
    refine (σ.move_one_move (σ.fuseOperation (r + 2)) _ _ _ _ _ _ _ _).2.2.trans ?_
    refine Eq.trans ?_ ((σ.fuseOperation (r + 2)).eq_one _ _ _ _ _ _).symm
    obtain ⟨_, _, e₁⟩ := (σ.fuseOperation (r + 2)).one_slide
      (σ.fuseOperation_slides (1 : Equiv.Perm (Fin (r + 2))))
      (P := rotateThree (r + 1) * fixFirst (rotateThree r)) (P' := P)
      (R := fixFirst (swapFirst r) * swapFirst (r + 1)) (R' := Q)
      (by rw [DiscJoining.fixFirst_one, DiscJoining.fixFirst_one, one_mul])
      (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) _ _
    exact e₁
  rw [h₀, slideAt_eq, slideAt_eq]
  refine DiscCocone.trans_square₃
    (t₁ := σ.move P (join_join_pair I e) (hl a b) ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫
      σ.move Q rfl (hr a b))
    (t₂ := σ.move P (pair_join_pair I e) (hl a b) ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫
      σ.move Q rfl (hr a b)) ?_ ?_ ?_
  · refine (DiscCocone.assoc_tail _ _ _ _).trans ?_
    refine ((congrArg (fun g => _ ≪≫ _ ≪≫ g) (σ.move_trans _ _ _ _ _ _)).trans
      ((σ.fuseOperation (r + 2)).eq_one _ _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ ((σ.move_trans_assoc _ _ _ _ _ _ _).trans
      ((σ.fuseOperation (r + 2)).eq_one _ _ _ _ _ _)).symm
    obtain ⟨_, _, e₁⟩ := (σ.fuseOperation (r + 2)).one_slide
      (σ.fuseOperation_slides (swapFirst r)) (P := P) (P' := P * swapFirst (r + 2))
      (R := swapFirst (r + 1) * Q) (R' := Q)
      (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))
      (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) _ _
    exact e₁
  · refine (DiscCocone.assoc_tail _ _ _ _).trans ?_
    exact (σ.transport_fuse_move (I.motionAt e).symm _ (fun t => I.motionAt_pair e _)
      _ _ _ _).symm
  · refine (DiscCocone.assoc_tail _ _ _ _).trans ?_
    show _ = DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫
      σ.move _ _ _
    refine (σ.eq_chain_left (σ.fuseOperation (r + 2)) (σ.fuseOperation (r + 1))
      _ _ _ _ _ _).2.2.trans ?_
    refine Eq.trans ?_ (σ.eq_chain_right (σ.fuseOperation (r + 2)) (σ.fuseOperation (r + 1))
      _ _ _ _ _ _).2.2.symm
    have slides₂ : (σ.fuseOperation (r + 1)).Slides 1 1 := by
      simpa only [DiscJoining.fixFirst_one] using σ.fuseOperation_slides
          (1 : Equiv.Perm (Fin (r + 1)))
    obtain ⟨_, _, e₁⟩ := (σ.fuseOperation (r + 2)).chain_slide (σ.fuseOperation (r + 1))
      (σ.fuseOperation_slides (swapFirst r)) slides₂ (P := P)
      (P' := fixFirst (fixFirst (swapFirst r)) * P) (Q := Q) (Q' := swapOuter r)
      (R := 1) (R' := 1) rfl
      (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) (one_mul _).symm _ _
    obtain ⟨_, _, e₂⟩ := σ.fuse_fuse_chain _ _
    obtain ⟨_, _, e₃⟩ := (σ.fuseOperation (r + 2)).chain_slide (σ.fuseOperation (r + 1))
      (σ.fuseOperation_slides (swapFirst r)) slides₂ (P := 1)
      (P' := reverseFour r * (fixFirst (fixFirst (swapFirst r)) * P)) (Q := Q) (Q' := swapOuter r)
      (R := swapFirst r) (R' := 1 * swapFirst r)
      (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))
      (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
      (by rw [one_mul, mul_one]) _ _
    exact (e₁.trans e₂).trans e₃.symm

/-- The end of the motion beside a family with a disc forgotten. -/
theorem join_join_drop (e : DiscEmbeddings o (r + 1)) :
    (DiscConfiguration.relabel (swapFirst r)).precomp
        (I.join (r + 1) (I.join r ((DiscConfiguration.drop r).precomp e))) =
      (DiscConfiguration.relabel 1).precomp
        ((DiscConfiguration.drop (r + 2)).precomp
          ((DiscConfiguration.relabel (rotateThree r)).precomp
          ((DiscConfiguration.relabel (swapFirst (r + 1))).precomp
            (I.join (r + 2) (I.join (r + 1) e))))) := by
  simpa only [Path.target, DiscConfiguration.relabel_one_precomp] using I.motionAt_drop e 1

/-- The start of the motion beside a family with a disc forgotten. -/
theorem pair_join_drop (e : DiscEmbeddings o (r + 1)) :
    (DiscConfiguration.pair r).precomp (I.join r ((DiscConfiguration.drop r).precomp e)) =
      (DiscConfiguration.relabel 1).precomp
        ((DiscConfiguration.drop (r + 2)).precomp
          ((DiscConfiguration.relabel (rotateThree r)).precomp
          ((DiscConfiguration.pair (r + 1)).precomp (I.join (r + 1) e)))) := by
  simpa only [Path.source, DiscConfiguration.relabel_one_precomp] using I.motionAt_drop e 0

/-- The slide commutes with forgetting. -/
theorem unit_slideAt (e : DiscEmbeddings o (r + 1)) (a b : A) (T : Fin r → A) :
    DiscJoining.shiftUnitAt I.toJoining (DiscJoining.shiftCocone I.toJoining σ b) a e T ≪≫
        slideAt I σ e a b (Fin.cons (𝟙_ A) T) =
      slideAt I σ _ a b T ≪≫ DiscJoining.shiftUnitAt I.toJoining σ (a ⊗ b) e T := by
  let Q := rotateThree r
  have hl : ∀ x y : A, (Fin.cons x (Fin.cons y T) : Fin (r + 2) → A) =
      Fin.cons x (Fin.cons y T) ∘ ⇑(1 : Equiv.Perm (Fin (r + 2))) := fun _ _ => rfl
  have hr : ∀ x y : A, (Fin.cons (𝟙_ A) (Fin.cons x (Fin.cons y T)) : Fin (r + 3) → A) =
      Fin.cons x (Fin.cons y (Fin.cons (𝟙_ A) T)) ∘ Q := fun x y =>
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
  have hj : I.join (r + 1) (I.join r ((DiscConfiguration.drop r).precomp e)) =
      (DiscConfiguration.relabel 1).precomp ((DiscConfiguration.drop (r + 2)).precomp
        ((DiscConfiguration.relabel Q).precomp (I.join (r + 2) (I.join (r + 1) e)))) := by
    rw [I.join_drop, I.join_drop, I.join_relabel, DiscConfiguration.relabel_one_precomp,
      ← DiscConfiguration.relabel_mul_precomp,
      show fixFirst (swapFirst r) * swapFirst (r + 1) = Q from
        Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))]
  have h₀ : DiscJoining.shiftUnitAt I.toJoining (DiscJoining.shiftCocone I.toJoining σ b) a e T =
      σ.move 1 hj (hl b a) ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move Q rfl (hr b a) := by
    show (DiscJoining.shiftValue I.toJoining σ b).cast _ _ ≪≫
        (σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move _ _ _) ≪≫
        ((DiscJoining.shiftValue I.toJoining σ b).cast _ _ ≪≫
            DiscValue.relabelAt (DiscJoining.shiftRelabel I.toJoining σ b _) _ _) = _
    refine (congrArg₂ (fun f g => f ≪≫ _ ≪≫ g)
      ((DiscJoining.shiftValue_cast I.toJoining σ b (I.join_drop e) rfl).trans (σ.cast_eq_move _ _))
      (DiscJoining.shiftValue_move I.toJoining σ b _ _ _)).trans ?_
    refine (congrArg (fun f => _ ≪≫ (f ≪≫ _) ≪≫ _) (σ.cast_eq_move _ _)).trans ?_
    refine (σ.move_one_move (σ.unitOperation (r + 2)) _ _ _ _ _ _ _ _).2.2.trans ?_
    refine Eq.trans ?_ ((σ.unitOperation (r + 2)).eq_one _ _ _ _ _ _).symm
    obtain ⟨_, _, e₁⟩ := (σ.unitOperation (r + 2)).one_slide
      (σ.unitOperation_slides (1 : Equiv.Perm (Fin (r + 2)))) (P := 1 * 1) (P' := 1)
      (R := fixFirst (swapFirst r) * swapFirst (r + 1)) (R' := Q) rfl
      (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) _ _
    exact e₁
  rw [h₀, slideAt_eq, slideAt_eq]
  refine DiscCocone.trans_square₃
    (t₁ := σ.move 1 (join_join_drop I e) (hl a b) ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫
      σ.move Q rfl (hr a b))
    (t₂ := σ.move 1 (pair_join_drop I e) (hl a b) ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫
      σ.move Q rfl (hr a b)) ?_ ?_ ?_
  · refine (DiscCocone.assoc_tail _ _ _ _).trans ?_
    refine ((congrArg (fun g => _ ≪≫ _ ≪≫ g) (σ.move_trans _ _ _ _ _ _)).trans
      ((σ.unitOperation (r + 2)).eq_one _ _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ ((σ.move_trans_assoc _ _ _ _ _ _ _).trans
      ((σ.unitOperation (r + 2)).eq_one _ _ _ _ _ _)).symm
    obtain ⟨_, _, e₁⟩ := (σ.unitOperation (r + 2)).one_slide
      (σ.unitOperation_slides (swapFirst r)) (P := 1) (P' := 1 * swapFirst r)
      (R := swapFirst (r + 1) * Q) (R' := Q) rfl
      (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) _ _
    exact e₁
  · refine (DiscCocone.assoc_tail _ _ _ _).trans ?_
    exact (σ.transport_unit_move (I.motionAt e).symm _
      (fun t => (I.motionAt_drop e (unitInterval.symm t)).trans
        (DiscConfiguration.relabel_one_precomp _).symm)
      _ _ _ _).symm
  · refine (DiscCocone.assoc_tail _ _ _ _).trans ?_
    show _ = DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫
      σ.move _ _ _
    refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ f ≪≫ _) (σ.cast_eq_move _ _)).symm
    refine (σ.eq_chain_left (σ.unitOperation (r + 2)) (σ.fuseOperation (r + 1))
      _ _ _ _ _ _).2.2.trans ?_
    refine Eq.trans ?_ (σ.eq_chain_right (σ.fuseOperation r) (σ.unitOperation (r + 1))
      _ _ _ _ _ _).2.2.symm
    have slides₂ : (σ.fuseOperation (r + 1)).Slides 1 1 := by
      simpa only [DiscJoining.fixFirst_one] using σ.fuseOperation_slides
          (1 : Equiv.Perm (Fin (r + 1)))
    obtain ⟨_, _, e₁⟩ := (σ.unitOperation (r + 2)).chain_slide (σ.fuseOperation (r + 1))
      (σ.unitOperation_slides (swapFirst r)) slides₂ (P := 1) (P' := swapFirst r * 1)
      (Q := Q) (Q' := swapOuter r) (R := 1) (R' := 1) rfl
      (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) (one_mul _).symm _ _
    have slides₁ : (σ.fuseOperation r).Slides 1 1 := by
      simpa only [DiscJoining.fixFirst_one] using σ.fuseOperation_slides (1 : Equiv.Perm (Fin r))
    have slides₃ : (σ.unitOperation (r + 1)).Slides 1 1 := by
      simpa only [DiscJoining.fixFirst_one] using σ.unitOperation_slides
          (1 : Equiv.Perm (Fin (r + 1)))
    obtain ⟨_, _, e₂⟩ := (σ.fuseOperation r).chain_slide (σ.unitOperation (r + 1)) slides₁ slides₃
      (P := 1) (P' := 1) (Q := 1) (Q' := 1) (R := swapFirst r) (R' := 1 * swapFirst r) rfl rfl
      (by rw [one_mul, mul_one]) _ _
    obtain ⟨_, _, e₃⟩ := σ.fuse_unit_chain _ _
    exact e₁.trans (e₂.trans e₃).symm

/-- The slide, as an isomorphism of the twice shifted cocone with the one shifted by the tensor
product. -/
def slideHom (a b : A) :
    (DiscJoining.shiftCocone I.toJoining (DiscJoining.shiftCocone I.toJoining σ b) a).Hom
        (DiscJoining.shiftCocone I.toJoining σ (a ⊗ b)) where
  iso r := NatIso.ofComponents
    (fun e => NatIso.ofComponents (fun X => slideAt I σ e.as a b X) fun {X Y} u =>
      slideAt_natural I σ e.as (𝟙 a) (𝟙 b) u rfl rfl (fun _ => rfl)
        (MonoidalCategory.id_tensorHom_id a b).symm fun _ => rfl)
    fun {e e'} p => by
      induction p using Quotient.inductionOn with
      | _ p => exact NatTrans.ext (funext fun X =>
          congrArg Iso.hom (transport_slideAt I σ p a b X))
  relabel_comm τ := by
    ext e X
    exact congrArg Iso.hom (relabel_slideAt I σ τ e.as a b X)
  fuse_comm r := by
    ext e X
    exact congrArg Iso.hom (fuse_slideAt I σ e.as a b X)
  unit_comm r := by
    ext e X
    exact congrArg Iso.hom (unit_slideAt I σ e.as a b X)

end MarkedInterval

end Canon

end
