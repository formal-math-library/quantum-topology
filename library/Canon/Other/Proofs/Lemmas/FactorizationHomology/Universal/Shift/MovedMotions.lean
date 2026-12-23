import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.MovedLaws

/-!
# The laws of motions at moved families

The associator, the unitors and the braiding of the coefficients are the motions of small discs
also between arbitrary moves.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscCocone

universe w v u vE uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} (σ : DiscCocone k A E o)
  {r : ℕ}

/-- An isomorphism of labels passes a move. -/
theorem move_mapIso (τ : Equiv.Perm (Fin r)) {e e' : DiscEmbeddings o r}
    {X X' Y Y' : Fin r → A} (he : e' = (DiscConfiguration.relabel τ).precomp e) (hX : X' = X ∘ τ)
    (hY : Y' = Y ∘ τ) (f : X ≅ Y) (g : X' ≅ Y')
    (h : ∀ i, g.hom i ≫ eqToHom (congrFun hY i) = eqToHom (congrFun hX i) ≫ f.hom (τ i)) :
    σ.move τ he hX ≪≫ σ.value.mapIso e f = σ.value.mapIso e' g ≪≫ σ.move τ he hY :=
  Iso.ext (σ.move_natural τ he hX hY f.hom g.hom h).symm

omit [Preadditive E] in
theorem assoc_inner {Z₀ Z₁ Z₂ Z₃ Z₄ : E} (m : Z₀ ≅ Z₁) (t : Z₁ ≅ Z₂) (f : Z₂ ≅ Z₃) (n : Z₃ ≅ Z₄) :
    m ≪≫ (t ≪≫ f) ≪≫ n = (m ≪≫ t) ≪≫ f ≪≫ n := by
  simp only [Iso.trans_assoc]

omit [Preadditive E] in
theorem assoc_six {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ Z : E} (m : Z₀ ≅ Z₁) (c : Z₁ ≅ Z₂) (g : Z₂ ≅ Z₃)
    (f : Z₃ ≅ Z₄) (c' : Z₄ ≅ Z₅) (g' : Z₅ ≅ Z₆) (f' : Z₆ ≅ Z₇) (n : Z₇ ≅ Z) :
    m ≪≫ (c ≪≫ g ≪≫ f ≪≫ c' ≪≫ g' ≪≫ f') ≪≫ n =
      (m ≪≫ (c ≪≫ g)) ≪≫ f ≪≫ (c' ≪≫ g') ≪≫ f' ≪≫ n := by
  simp only [Iso.trans_assoc]

omit [Preadditive E] in
theorem assoc_three {Z₀ Z₁ Z₂ Z₃ Z₄ Z : E} (m : Z₀ ≅ Z₁) (c : Z₁ ≅ Z₂) (g : Z₂ ≅ Z₃) (f : Z₃ ≅ Z₄)
    (n : Z₄ ≅ Z) : m ≪≫ (c ≪≫ g ≪≫ f) ≪≫ n = (m ≪≫ (c ≪≫ g)) ≪≫ f ≪≫ n := by
  simp only [Iso.trans_assoc]

/-- Rebracketing two splittings, at moved families. -/
theorem fuse_assoc_move {P : Equiv.Perm (Fin (r + 3))} {R : Equiv.Perm (Fin (r + 1))} {a b c : A}
    {T : Fin r → A} {eL eL' : DiscEmbeddings o (r + 3)} {eB eR : DiscEmbeddings o (r + 1)}
    {XL : Fin (r + 3) → A} {XR XR' : Fin (r + 1) → A}
    (hP : eL = (DiscConfiguration.relabel P).precomp
      ((DiscConfiguration.pair (r + 1)).precomp ((DiscConfiguration.pair r).precomp eB)))
    (hP' : XL = Fin.cons a (Fin.cons b (Fin.cons c T)) ∘ P)
    (hR : eB = (DiscConfiguration.relabel R).precomp eR)
    (hR' : Fin.cons ((a ⊗ b) ⊗ c) T = XR ∘ R) (hS : Fin.cons (a ⊗ (b ⊗ c)) T = XR' ∘ R)
    (g : XR ≅ XR')
    (hg : ∀ i, (DiscTuple.consIso (α_ a b c) T).hom i ≫ eqToHom (congrFun hS i) =
      eqToHom (congrFun hR' i) ≫ g.hom (R i))
    (q : Path eL eL')
    (hq : ∀ t, q t =
      (DiscConfiguration.relabel P).precomp (((DiscMotion.assoc r).config t).precomp eB)) :
    ∃ he hX, σ.move P hP hP' ≪≫ DiscValue.fuseAt σ.fuse _
        (Fin.cons a (Fin.cons b (Fin.cons c T))) ≪≫
        DiscValue.fuseAt σ.fuse eB (Fin.cons (a ⊗ b) (Fin.cons c T)) ≪≫ σ.move R hR hR' ≪≫
        σ.value.mapIso eR g =
      σ.value.transport q XL ≪≫ (σ.fuseOperation (r + 1)).chain (σ.fuseOperation r)
        (eR := eR) (XR := XR') (rotateThree r * P) (swapFirst r) R he hX := by
  have hf : eL' = (DiscConfiguration.relabel P).precomp
      ((DiscConfiguration.relabel (rotateThree r)).precomp
      ((DiscConfiguration.pair (r + 1)).precomp ((DiscConfiguration.relabel (swapFirst r)).precomp
        ((DiscConfiguration.pair r).precomp eB)))) := by
    rw [← DiscMotion.assoc_one, ← hq 1, q.target]
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  refine ((congrArg (fun f => _ ≪≫ _ ≪≫ _ ≪≫ f) (σ.move_mapIso R hR hR' hS g _ hg)).trans ?_)
  have law := congrArg (fun f => σ.move P hP hP' ≪≫ f ≪≫ σ.move R hR hS) (σ.fuse_assoc eB a b c T)
  simp only [Iso.trans_assoc] at law
  refine Eq.trans (Eq.trans (congrArg (fun f => _ ≪≫ _ ≪≫ f) (Iso.trans_assoc _ _ _).symm) law) ?_
  refine (assoc_inner _ _ _ _).trans ((congrArg (fun f => f ≪≫ _)
    (σ.transport_move P _ q hq hP hf hP').symm).trans
      ((Iso.trans_assoc _ _ _).trans (congrArg (fun f => _ ≪≫ f) ?_)))
  refine (assoc_six _ _ _ _ _ _ _ _).trans ((congrArg (fun f => f ≪≫ _)
    (σ.move_trans P (rotateThree r) hf hP' rfl (DiscTuple.cons_rotateThree _ _ _ _))).trans ?_)
  exact (σ.fuseOperation (r + 1)).eq_chain (σ.fuseOperation r) _ _ _ _ _ _ _ _ _

/-- The unit on the left, at moved families. -/
theorem fuse_unit_left_move {P R : Equiv.Perm (Fin (r + 1))} {a : A} {T : Fin r → A}
    {eL eL' eB eR : DiscEmbeddings o (r + 1)} {XL XR XR' : Fin (r + 1) → A}
    (hP : eL = (DiscConfiguration.relabel P).precomp
      ((DiscConfiguration.drop (r + 1)).precomp ((DiscConfiguration.pair r).precomp eB)))
    (hP' : XL = Fin.cons a T ∘ P)
    (hR : eB = (DiscConfiguration.relabel R).precomp eR)
    (hR' : Fin.cons (𝟙_ A ⊗ a) T = XR ∘ R) (hS : Fin.cons a T = XR' ∘ R) (g : XR ≅ XR')
    (hg : ∀ i, (DiscTuple.consIso (λ_ a) T).hom i ≫ eqToHom (congrFun hS i) =
      eqToHom (congrFun hR' i) ≫ g.hom (R i))
    (q : Path eL eL')
    (hq : ∀ t, q t = (DiscConfiguration.relabel P).precomp
      (((DiscMotion.grow r 1 norm_one).config t).precomp eB)) :
    ∃ he hX, σ.move P hP hP' ≪≫ DiscValue.unitAt σ.unit _ (Fin.cons a T) ≪≫
        DiscValue.fuseAt σ.fuse eB (Fin.cons (𝟙_ A) (Fin.cons a T)) ≪≫ σ.move R hR hR' ≪≫
        σ.value.mapIso eR g =
      σ.value.transport q XL ≪≫ σ.move (e := eR) (X := XR') (R * P) he hX := by
  have hf : eL' = (DiscConfiguration.relabel P).precomp eB := by
    rw [← q.target, hq 1, DiscMotion.grow_one]
  refine ⟨hf.trans (by rw [hR, DiscConfiguration.relabel_mul_precomp]),
    hP'.trans (by rw [hS, Equiv.Perm.coe_mul, Function.comp_assoc]), ?_⟩
  refine ((congrArg (fun f => _ ≪≫ _ ≪≫ _ ≪≫ f) (σ.move_mapIso R hR hR' hS g _ hg)).trans ?_)
  have law := congrArg (fun f => σ.move P hP hP' ≪≫ f ≪≫ σ.move R hR hS)
    (σ.fuse_unit_left eB a T)
  simp only [Iso.trans_assoc] at law
  refine law.trans ?_
  rw [DiscValue.transportMotion, ← Iso.trans_assoc (σ.move P hP hP'),
    ← σ.transport_move P _ q hq hP hf hP', Iso.trans_assoc]
  exact congrArg (fun f => _ ≪≫ f) (σ.move_trans _ _ _ _ _ _)

/-- The unit on the right, at moved families. -/
theorem fuse_unit_right_move {P R : Equiv.Perm (Fin (r + 1))} {a : A} {T : Fin r → A}
    {eL eL' eB eR : DiscEmbeddings o (r + 1)} {XL XR XR' : Fin (r + 1) → A}
    (hP : eL = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.drop (r + 1)).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp ((DiscConfiguration.pair r).precomp eB))))
    (hP' : XL = Fin.cons a T ∘ P)
    (hR : eB = (DiscConfiguration.relabel R).precomp eR)
    (hR' : Fin.cons (a ⊗ 𝟙_ A) T = XR ∘ R) (hS : Fin.cons a T = XR' ∘ R) (g : XR ≅ XR')
    (hg : ∀ i, (DiscTuple.consIso (ρ_ a) T).hom i ≫ eqToHom (congrFun hS i) =
      eqToHom (congrFun hR' i) ≫ g.hom (R i))
    (q : Path eL eL')
    (hq : ∀ t, q t = (DiscConfiguration.relabel P).precomp
      (((DiscMotion.grow r (-1) (by simp)).config t).precomp eB)) :
    ∃ he hX, σ.move P hP hP' ≪≫ DiscValue.unitAt σ.unit _ (Fin.cons a T) ≪≫
        σ.move (swapFirst r) rfl (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.fuseAt σ.fuse eB (Fin.cons a (Fin.cons (𝟙_ A) T)) ≪≫ σ.move R hR hR' ≪≫
        σ.value.mapIso eR g =
      σ.value.transport q XL ≪≫ σ.move (e := eR) (X := XR') (R * P) he hX := by
  have hf : eL' = (DiscConfiguration.relabel P).precomp eB := by
    rw [← q.target, hq 1, DiscMotion.grow_one]
  refine ⟨hf.trans (by rw [hR, DiscConfiguration.relabel_mul_precomp]),
    hP'.trans (by rw [hS, Equiv.Perm.coe_mul, Function.comp_assoc]), ?_⟩
  refine ((congrArg (fun f => _ ≪≫ _ ≪≫ _ ≪≫ _ ≪≫ f)
    (σ.move_mapIso R hR hR' hS g _ hg)).trans ?_)
  have law := congrArg (fun f => σ.move P hP hP' ≪≫ f ≪≫ σ.move R hR hS)
    (σ.fuse_unit_right eB a T)
  simp only [Iso.trans_assoc, σ.cast_relabelAt_assoc] at law
  refine law.trans ?_
  rw [DiscValue.transportMotion, ← Iso.trans_assoc (σ.move P hP hP'),
    ← σ.transport_move P _ q hq hP hf hP', Iso.trans_assoc]
  exact congrArg (fun f => _ ≪≫ f) (σ.move_trans _ _ _ _ _ _)

/-- The braiding, at moved families. -/
theorem fuse_braiding_move {P : Equiv.Perm (Fin (r + 2))} {R : Equiv.Perm (Fin (r + 1))} {a b : A}
    {T : Fin r → A} {eL eL' : DiscEmbeddings o (r + 2)} {eB eR : DiscEmbeddings o (r + 1)}
    {XL : Fin (r + 2) → A} {XR XR' : Fin (r + 1) → A}
    (hP : eL = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.pair r).precomp eB))
    (hP' : XL = Fin.cons a (Fin.cons b T) ∘ P)
    (hR : eB = (DiscConfiguration.relabel R).precomp eR)
    (hR' : Fin.cons (a ⊗ b) T = XR ∘ R) (hS : Fin.cons (b ⊗ a) T = XR' ∘ R) (g : XR ≅ XR')
    (hg : ∀ i, (DiscTuple.consIso (β_ a b) T).hom i ≫ eqToHom (congrFun hS i) =
      eqToHom (congrFun hR' i) ≫ g.hom (R i))
    (q : Path eL eL')
    (hq : ∀ t, q t =
      (DiscConfiguration.relabel P).precomp (((DiscMotion.halfTurn r).config t).precomp eB)) :
    ∃ he hX, σ.move P hP hP' ≪≫ DiscValue.fuseAt σ.fuse eB (Fin.cons a (Fin.cons b T)) ≪≫
        σ.move R hR hR' ≪≫ σ.value.mapIso eR g =
      σ.value.transport q XL ≪≫ (σ.fuseOperation r).one
        (eR := eR) (XR := XR') (swapFirst r * P) R he hX := by
  have hf : eL' = (DiscConfiguration.relabel P).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp
          ((DiscConfiguration.pair r).precomp eB)) := by
    rw [← DiscMotion.halfTurn_one, ← hq 1, q.target]
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  refine ((congrArg (fun f => _ ≪≫ _ ≪≫ f) (σ.move_mapIso R hR hR' hS g _ hg)).trans ?_)
  have law := congrArg (fun f => σ.move P hP hP' ≪≫ f ≪≫ σ.move R hR hS)
    (σ.fuse_braiding eB a b T)
  simp only [Iso.trans_assoc] at law
  refine law.trans ?_
  refine (assoc_inner _ _ _ _).trans ((congrArg (fun f => f ≪≫ _)
    (σ.transport_move P _ q hq hP hf hP').symm).trans
      ((Iso.trans_assoc _ _ _).trans (congrArg (fun f => _ ≪≫ f) ?_)))
  refine (assoc_three _ _ _ _ _).trans ((congrArg (fun f => f ≪≫ _)
    (σ.move_trans P (swapFirst r) hf hP' rfl (DiscTuple.cons_swapFirst _ _ _))).trans ?_)
  exact (σ.fuseOperation r).eq_one _ _ _ _ _ _

end Canon.DiscCocone

end
