import Canon.Lemmas.SimplicialPresheaf.Discrete

/-! # Levelwise discrete Δ-spaces

A simplicial set `K`, made a levelwise discrete Δ-space, receives maps from the representable
`Y_[n]` as its `n`-simplices.

* It sees a map out of a pushout `Y_[a] ⊔_{Y_[0]} Y_[b]` of representables as a bijection on maps
  exactly when its simplices glue uniquely along the two legs
  (`bijective_comp_pushout_stdSimplex_iff`).
* The map `K_[n] ⟶ K_[a] ×_{K_[0]} K_[b]` of two faces is an isomorphism when its simplices glue
  uniquely along the two faces (`isIso_pullback_lift_of_existsUnique`). Conversely, they glue
  uniquely as soon as this map is a weak equivalence after `K` is replaced by a levelwise weakly
  equivalent Δ-space (`existsUnique_of_weakEquivalences_pullback_lift`): a weak equivalence
  cannot be told from a bijection by maps into discrete simplicial sets.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory.DiscretePresheaf

section Representable

/-- The Yoneda lemma for levelwise discrete Δ-spaces: maps from the representable `Y_[n]` to a
simplicial set `X`, made a levelwise discrete Δ-space, are the `n`-simplices of `X`. -/
def discYonedaEquiv (n : ℕ) (X : SSet.{0}) :
    ((Δ[n] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      X ⋙ Functor.const SimplexCategoryᵒᵖ) ≃ X _⦋n⦌ :=
  (discHomEquiv Δ[n] X).trans SSet.yonedaEquiv

/-- Under the Yoneda lemma, precomposition with the map of representables of `f : [m] ⟶ [n]` is
the simplicial operator of `f`. -/
theorem discYonedaEquiv_comp {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (X : SSet.{0})
    (φ : (Δ[n] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      X ⋙ Functor.const SimplexCategoryᵒᵖ) :
    discYonedaEquiv m X (Functor.whiskerRight (SSet.stdSimplex.map f)
        (Functor.const SimplexCategoryᵒᵖ) ≫ φ) =
      X.map f.op (discYonedaEquiv n X φ) :=
  (SSet.yonedaEquiv_naturality f (discHomEquiv Δ[n] X φ)).symm

/-- Let `t : Y_[a] ⊔_{Y_[0]} Y_[b] ⟶ Y_[n]` be a map of levelwise discrete Δ-spaces, the pushout
being formed along the vertices `u` of `[a]` and `v` of `[b]`, and the two legs of `t` being the
maps of `cL : [a] ⟶ [n]` and `cR : [b] ⟶ [n]`. A simplicial set `X`, made a levelwise discrete
Δ-space, sees `t` as a bijection on maps exactly when every pair of an `a`-simplex and a
`b`-simplex, the vertex `u` of the first being the vertex `v` of the second, is the pair of the
faces along `cL` and `cR` of exactly one `n`-simplex. -/
theorem bijective_comp_pushout_stdSimplex_iff {a b n : ℕ} (u : ⦋0⦌ ⟶ ⦋a⦌) (v : ⦋0⦌ ⟶ ⦋b⦌)
    (cL : ⦋a⦌ ⟶ ⦋n⦌) (cR : ⦋b⦌ ⟶ ⦋n⦌)
    (t : pushout
        (Functor.whiskerRight (SSet.stdSimplex.{0}.map u) (Functor.const SimplexCategoryᵒᵖ))
        (Functor.whiskerRight (SSet.stdSimplex.{0}.map v) (Functor.const SimplexCategoryᵒᵖ)) ⟶
      (Δ[n] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ)
    (hL : pushout.inl _ _ ≫ t =
      Functor.whiskerRight (SSet.stdSimplex.map cL) (Functor.const SimplexCategoryᵒᵖ))
    (hR : pushout.inr _ _ ≫ t =
      Functor.whiskerRight (SSet.stdSimplex.map cR) (Functor.const SimplexCategoryᵒᵖ))
    (X : SSet.{0}) :
    Function.Bijective (fun ψ : (Δ[n] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
        X ⋙ Functor.const SimplexCategoryᵒᵖ => t ≫ ψ) ↔
      ∀ (p : X _⦋a⦌) (q : X _⦋b⦌), X.map u.op p = X.map v.op q →
        ∃! z : X _⦋n⦌, X.map cL.op z = p ∧ X.map cR.op z = q := by
  constructor
  · intro h p q hpq
    have w : Functor.whiskerRight (SSet.stdSimplex.map u) (Functor.const SimplexCategoryᵒᵖ) ≫
        (discYonedaEquiv a X).symm p =
        Functor.whiskerRight (SSet.stdSimplex.map v) (Functor.const SimplexCategoryᵒᵖ) ≫
          (discYonedaEquiv b X).symm q := by
      apply (discYonedaEquiv 0 X).injective
      rw [discYonedaEquiv_comp, discYonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hpq]
    obtain ⟨φ, hφ⟩ := h.2 (pushout.desc _ _ w)
    have hφ' : t ≫ φ = pushout.desc _ _ w := hφ
    refine ⟨discYonedaEquiv n X φ, ⟨?_, ?_⟩, fun z' hz' => ?_⟩
    · rw [← discYonedaEquiv_comp, ← hL, Category.assoc, hφ', pushout.inl_desc,
        Equiv.apply_symm_apply]
    · rw [← discYonedaEquiv_comp, ← hR, Category.assoc, hφ', pushout.inr_desc,
        Equiv.apply_symm_apply]
    · rw [← (discYonedaEquiv n X).apply_symm_apply z']
      refine congrArg _ (h.1 (pushout.hom_ext ?_ ?_))
      · change pushout.inl _ _ ≫ t ≫ _ = pushout.inl _ _ ≫ t ≫ φ
        rw [hφ', pushout.inl_desc, ← Category.assoc, hL]
        apply (discYonedaEquiv a X).injective
        rw [discYonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hz'.1]
      · change pushout.inr _ _ ≫ t ≫ _ = pushout.inr _ _ ≫ t ≫ φ
        rw [hφ', pushout.inr_desc, ← Category.assoc, hR]
        apply (discYonedaEquiv b X).injective
        rw [discYonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hz'.2]
  · intro h
    have hcompat : ∀ z : X _⦋n⦌, X.map u.op (X.map cL.op z) = X.map v.op (X.map cR.op z) := by
      intro z
      have e := congrArg (fun θ => discYonedaEquiv 0 X (θ ≫ (discYonedaEquiv n X).symm z))
        (pushout.condition_assoc t)
      simp only [hL, hR, Category.assoc, discYonedaEquiv_comp, Equiv.apply_symm_apply] at e
      exact e
    refine bijective_comp_of_pushout _ _ t (fun φ φ' h1 h2 => ?_) fun α β hαβ => ?_
    · rw [← Category.assoc, ← Category.assoc, hL] at h1
      rw [← Category.assoc, ← Category.assoc, hR] at h2
      have e1 := congrArg (discYonedaEquiv a X) h1
      have e2 := congrArg (discYonedaEquiv b X) h2
      rw [discYonedaEquiv_comp, discYonedaEquiv_comp] at e1 e2
      obtain ⟨z, -, hz⟩ := h _ _ (hcompat (discYonedaEquiv n X φ'))
      exact (discYonedaEquiv n X).injective ((hz _ ⟨e1, e2⟩).trans (hz _ ⟨rfl, rfl⟩).symm)
    · have e := congrArg (discYonedaEquiv 0 X) hαβ
      rw [discYonedaEquiv_comp, discYonedaEquiv_comp] at e
      obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := h _ _ e
      refine ⟨(discYonedaEquiv n X).symm z, ?_, ?_⟩
      · rw [← Category.assoc, hL]
        apply (discYonedaEquiv a X).injective
        rw [discYonedaEquiv_comp, Equiv.apply_symm_apply, hz1]
      · rw [← Category.assoc, hR]
        apply (discYonedaEquiv b X).injective
        rw [discYonedaEquiv_comp, Equiv.apply_symm_apply, hz2]

end Representable

section SegalMap

universe u

/-- Two simplices of a pullback of simplicial sets with the same components are equal. -/
theorem pullback_ext_simplex {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C}
    {n : SimplexCategoryᵒᵖ} {p q : (pullback f g).obj n}
    (h₁ : (pullback.fst f g).app n p = (pullback.fst f g).app n q)
    (h₂ : (pullback.snd f g).app n p = (pullback.snd f g).app n q) : p = q := by
  induction n using Opposite.rec with | _ n => ?_
  apply SSet.yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ ?_
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]

/-- A pullback of simplicial sets has a vertex with any given pair of components that agree in
the base. -/
theorem exists_pullback_vertex {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C) (x : A _⦋0⦌)
    (y : B _⦋0⦌) (h : f.app _ x = g.app _ y) :
    ∃ w : (pullback f g) _⦋0⦌,
      (pullback.fst f g).app _ w = x ∧ (pullback.snd f g).app _ w = y := by
  have e : SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm y ≫ g := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, h]
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ e), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A pullback of levelwise constant simplicial sets is levelwise constant. -/
theorem isLevelwiseConstant_pullback {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hA : IsLevelwiseConstant A) (hB : IsLevelwiseConstant B) :
    IsLevelwiseConstant (pullback f g) := by
  intro n k x φ ψ
  refine pullback_ext_simplex ?_ ?_
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact hA _ φ ψ
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact hB _ φ ψ

variable (K : SSet.{0}) {a b n : ℕ} (u : ⦋0⦌ ⟶ ⦋a⦌) (v : ⦋0⦌ ⟶ ⦋b⦌) (cL : ⦋a⦌ ⟶ ⦋n⦌)
  (cR : ⦋b⦌ ⟶ ⦋n⦌)

/-- For a simplicial set `K`, made a levelwise discrete Δ-space, the map
`K_[n] ⟶ K_[a] ×_{K_[0]} K_[b]` of the faces along `cL : [a] ⟶ [n]` and `cR : [b] ⟶ [n]`, the
pullback being formed over the vertices `u` of `[a]` and `v` of `[b]`, is an isomorphism as soon
as every pair of an `a`-simplex and a `b`-simplex, the vertex `u` of the first being the vertex
`v` of the second, is the pair of the faces along `cL` and `cR` of exactly one `n`-simplex. -/
theorem isIso_pullback_lift_of_existsUnique
    (w : (K ⋙ Functor.const SimplexCategoryᵒᵖ).map cL.op ≫
        (K ⋙ Functor.const SimplexCategoryᵒᵖ).map u.op =
      (K ⋙ Functor.const SimplexCategoryᵒᵖ).map cR.op ≫
        (K ⋙ Functor.const SimplexCategoryᵒᵖ).map v.op)
    (h : ∀ (p : K _⦋a⦌) (q : K _⦋b⦌), K.map u.op p = K.map v.op q →
      ∃! z : K _⦋n⦌, K.map cL.op z = p ∧ K.map cR.op z = q) :
    IsIso (pullback.lift _ _ w) := by
  let X : SimplexCategoryᵒᵖ ⥤ SSet.{0} := K ⋙ Functor.const SimplexCategoryᵒᵖ
  let f : X.obj (op ⦋a⦌) ⟶ X.obj (op ⦋0⦌) := X.map u.op
  let g : X.obj (op ⦋b⦌) ⟶ X.obj (op ⦋0⦌) := X.map v.op
  let s : X.obj (op ⦋n⦌) ⟶ pullback f g := pullback.lift _ _ w
  have h₁ : ∀ z : K _⦋n⦌, (pullback.fst f g).app (op ⦋0⦌) (s.app (op ⦋0⦌) z) = K.map cL.op z :=
    fun z => congrArg (fun φ : X.obj (op ⦋n⦌) ⟶ X.obj (op ⦋a⦌) => φ.app (op ⦋0⦌) z)
      (pullback.lift_fst _ _ _)
  have h₂ : ∀ z : K _⦋n⦌, (pullback.snd f g).app (op ⦋0⦌) (s.app (op ⦋0⦌) z) = K.map cR.op z :=
    fun z => congrArg (fun φ : X.obj (op ⦋n⦌) ⟶ X.obj (op ⦋b⦌) => φ.app (op ⦋0⦌) z)
      (pullback.lift_snd _ _ _)
  have hc : ∀ y : (pullback f g) _⦋0⦌, K.map u.op ((pullback.fst f g).app (op ⦋0⦌) y) =
      K.map v.op ((pullback.snd f g).app (op ⦋0⦌) y) := fun y =>
    congrArg (fun φ : pullback f g ⟶ X.obj (op ⦋0⦌) => φ.app (op ⦋0⦌) y) pullback.condition
  refine IsLevelwiseConstant.isIso (fun _ _ _ _ _ => rfl)
    (isLevelwiseConstant_pullback f g (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl) s ⟨?_, ?_⟩
  · intro (z : K _⦋n⦌) (z' : K _⦋n⦌) hzz'
    have e₁ := ((h₁ z).symm.trans
      (congrArg ((pullback.fst f g).app (op ⦋0⦌)) hzz')).trans (h₁ z')
    have e₂ := ((h₂ z).symm.trans
      (congrArg ((pullback.snd f g).app (op ⦋0⦌)) hzz')).trans (h₂ z')
    obtain ⟨_, -, hw⟩ := h _ _ ((congrArg₂ (fun x y => K.map u.op x = K.map v.op y)
      (h₁ z') (h₂ z')).mp (hc (s.app (op ⦋0⦌) z')))
    exact (hw z ⟨e₁, e₂⟩).trans (hw z' ⟨rfl, rfl⟩).symm
  · intro y
    obtain ⟨z, ⟨hz₁, hz₂⟩, -⟩ := h _ _ (hc y)
    exact ⟨z, pullback_ext_simplex ((h₁ z).trans hz₁) ((h₂ z).trans hz₂)⟩

/-- Let `j : K ⟶ R` be a levelwise weak equivalence of Δ-spaces from a simplicial set `K`, made a
levelwise discrete Δ-space. If the map `R_[n] ⟶ R_[a] ×_{R_[0]} R_[b]` of the faces along
`cL : [a] ⟶ [n]` and `cR : [b] ⟶ [n]`, the pullback being formed over the vertices `u` of `[a]`
and `v` of `[b]`, is a weak equivalence, then every pair of an `a`-simplex and a `b`-simplex of
`K`, the vertex `u` of the first being the vertex `v` of the second, is the pair of the faces
along `cL` and `cR` of exactly one `n`-simplex of `K`. -/
theorem existsUnique_of_weakEquivalences_pullback_lift {R : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (j : K ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ R) (hj : ∀ m, SSet.weakEquivalences (j.app m))
    (w : R.map cL.op ≫ R.map u.op = R.map cR.op ≫ R.map v.op)
    (hs : SSet.weakEquivalences (pullback.lift _ _ w))
    (p : K _⦋a⦌) (q : K _⦋b⦌) (hpq : K.map u.op p = K.map v.op q) :
    ∃! z : K _⦋n⦌, K.map cL.op z = p ∧ K.map cR.op z = q := by
  let X : SimplexCategoryᵒᵖ ⥤ SSet.{0} := K ⋙ Functor.const SimplexCategoryᵒᵖ
  let P := pullback (R.map u.op) (R.map v.op)
  let s : R.obj (op ⦋n⦌) ⟶ P := pullback.lift _ _ w
  -- the composite `K_[n] ⟶ R_[n] ⟶ R_[a] ×_{R_[0]} R_[b]` and its two components
  let J : X.obj (op ⦋n⦌) ⟶ P := j.app (op ⦋n⦌) ≫ s
  have hJ₁ : J ≫ pullback.fst _ _ = X.map cL.op ≫ j.app (op ⦋a⦌) := by
    rw [Category.assoc, pullback.lift_fst, j.naturality]
  have hJ₂ : J ≫ pullback.snd _ _ = X.map cR.op ≫ j.app (op ⦋b⦌) := by
    rw [Category.assoc, pullback.lift_snd, j.naturality]
  have hJ₁' : ∀ z : K _⦋n⦌, (pullback.fst _ _ : P ⟶ _).app (op ⦋0⦌) (J.app (op ⦋0⦌) z) =
      (j.app (op ⦋a⦌)).app (op ⦋0⦌) (K.map cL.op z) := fun z =>
    congrArg (fun φ : X.obj (op ⦋n⦌) ⟶ R.obj (op ⦋a⦌) => φ.app (op ⦋0⦌) z) hJ₁
  have hJ₂' : ∀ z : K _⦋n⦌, (pullback.snd _ _ : P ⟶ _).app (op ⦋0⦌) (J.app (op ⦋0⦌) z) =
      (j.app (op ⦋b⦌)).app (op ⦋0⦌) (K.map cR.op z) := fun z =>
    congrArg (fun φ : X.obj (op ⦋n⦌) ⟶ R.obj (op ⦋b⦌) => φ.app (op ⦋0⦌) z) hJ₂
  -- uniqueness: the two faces determine the image in the pullback
  have huniq : ∀ z z' : K _⦋n⦌, K.map cL.op z = K.map cL.op z' →
      K.map cR.op z = K.map cR.op z' → z = z' := by
    intro z z' h₁ h₂
    obtain ⟨ψ₀, hψ₀⟩ := exists_comp_eq (hj (op ⦋n⦌))
      ((Functor.const _).map (↾fun σ : K _⦋n⦌ => σ = z) : X.obj (op ⦋n⦌) ⟶ disc Prop)
    obtain ⟨ψ, hψ⟩ := exists_comp_eq hs ψ₀
    have e : J.app (op ⦋0⦌) z = J.app (op ⦋0⦌) z' :=
      pullback_ext_simplex (by rw [hJ₁', hJ₁', h₁]) (by rw [hJ₂', hJ₂', h₂])
    have hJψ : J ≫ ψ = (Functor.const _).map (↾fun σ : K _⦋n⦌ => σ = z) := by
      rw [Category.assoc, hψ, hψ₀]
    have k₁ : ψ.app (op ⦋0⦌) (J.app (op ⦋0⦌) z) = (z = z) :=
      congrArg (fun φ : X.obj (op ⦋n⦌) ⟶ disc Prop => φ.app (op ⦋0⦌) z) hJψ
    have k₂ : ψ.app (op ⦋0⦌) (J.app (op ⦋0⦌) z') = (z' = z) :=
      congrArg (fun φ : X.obj (op ⦋n⦌) ⟶ disc Prop => φ.app (op ⦋0⦌) z') hJψ
    rw [e] at k₁
    exact ((k₂.symm.trans k₁).mpr rfl).symm
  -- existence: otherwise the image of `K_[n]` misses the component of `(p, q)`
  have hex : ∃ z : K _⦋n⦌, K.map cL.op z = p ∧ K.map cR.op z = q := by
    by_contra hno
    obtain ⟨χ, hχ⟩ := exists_comp_eq (hj (op ⦋a⦌))
      ((Functor.const _).map (↾fun e : K _⦋a⦌ => e = p) : X.obj (op ⦋a⦌) ⟶ disc Prop)
    obtain ⟨χ', hχ'⟩ := exists_comp_eq (hj (op ⦋b⦌))
      ((Functor.const _).map (↾fun e : K _⦋b⦌ => e = q) : X.obj (op ⦋b⦌) ⟶ disc Prop)
    let χP : P ⟶ disc Prop :=
      { app m := ↾fun x => (pullback.fst _ _ ≫ χ).app m x ∧ (pullback.snd _ _ ≫ χ').app m x
        naturality m m' θ := by
          ext x
          exact congrArg₂ And (app_map _ θ x) (app_map _ θ x) }
    let falseP : P ⟶ disc Prop := { app m := ↾fun _ => False }
    have h₁ : J ≫ χP = J ≫ falseP := by
      ext m σ
      have e₁ := congrArg (fun φ : X.obj (op ⦋n⦌) ⟶ disc Prop => φ.app m σ)
        (show J ≫ pullback.fst _ _ ≫ χ =
          X.map cL.op ≫ (Functor.const _).map (↾fun e : K _⦋a⦌ => e = p) by
          rw [← Category.assoc, hJ₁, Category.assoc, hχ])
      have e₂ := congrArg (fun φ : X.obj (op ⦋n⦌) ⟶ disc Prop => φ.app m σ)
        (show J ≫ pullback.snd _ _ ≫ χ' =
          X.map cR.op ≫ (Functor.const _).map (↾fun e : K _⦋b⦌ => e = q) by
          rw [← Category.assoc, hJ₂, Category.assoc, hχ'])
      simp only at e₁ e₂
      exact eq_false fun hσ => hno ⟨σ, e₁.mp hσ.1, e₂.mp hσ.2⟩
    have h₂ : χP = falseP :=
      eq_of_comp_eq hs (eq_of_comp_eq (hj (op ⦋n⦌)) (by simpa only [Category.assoc, J] using h₁))
    obtain ⟨y, hy₁, hy₂⟩ := exists_pullback_vertex (R.map u.op) (R.map v.op)
      ((j.app (op ⦋a⦌)).app (op ⦋0⦌) p) ((j.app (op ⦋b⦌)).app (op ⦋0⦌) q) (by
        change (j.app _ ≫ R.map _).app _ p = (j.app _ ≫ R.map _).app _ q
        rw [← j.naturality, ← j.naturality]
        exact congrArg ((j.app (op ⦋0⦌)).app (op ⦋0⦌)) hpq)
    have k₁ := congrArg (fun φ : X.obj (op ⦋a⦌) ⟶ disc Prop => φ.app (op ⦋0⦌) p) hχ
    have k₂ := congrArg (fun φ : X.obj (op ⦋b⦌) ⟶ disc Prop => φ.app (op ⦋0⦌) q) hχ'
    refine (congrArg (fun φ : P ⟶ disc Prop => φ.app (op ⦋0⦌) y) h₂).mp ⟨?_, ?_⟩
    · change χ.app _ ((pullback.fst _ _ : P ⟶ _).app _ y)
      rw [hy₁]
      exact k₁.mpr rfl
    · change χ'.app _ ((pullback.snd _ _ : P ⟶ _).app _ y)
      rw [hy₂]
      exact k₂.mpr rfl
  obtain ⟨z, hz₁, hz₂⟩ := hex
  exact ⟨z, ⟨hz₁, hz₂⟩, fun z' hz' => huniq z' z (hz'.1.trans hz₁.symm) (hz'.2.trans hz₂.symm)⟩

end SegalMap

end CategoryTheory.DiscretePresheaf
