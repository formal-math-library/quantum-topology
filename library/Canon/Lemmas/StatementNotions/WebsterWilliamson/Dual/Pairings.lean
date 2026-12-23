import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.EigenvalueBounds

/-!
# Dual representations

Let two commuting operators act on each of two vector spaces `Y` and `X`. A pairing of these spaces
is perfect on the elements that the second operators fix, and the first operators multiply it by a
number `c`. Then every eigenvalue on the fixed elements of `X` is the quotient of `c` by one on
those of `Y`.

## Main definitions

* `WebsterWilliamson.IsDualPairing c β`: the properties of the pairing `β`.
* `WebsterWilliamson.IsDualAt c E G X`: the values at `X` of a contravariant functor `E` and a
  covariant functor `G` have such a pairing, which is compatible with the endomorphisms of `X`.

## Main results

* `WebsterWilliamson.IsDualAt.hasEigenvaluesIn`: the eigenvalues.
* `WebsterWilliamson.IsDualAt.of_retract`: direct summands.
* `WebsterWilliamson.IsDualAt.of_scalarExtension`: extensions of scalars.
-/

open CategoryTheory Opposite Idempotents

noncomputable section

namespace WebsterWilliamson

variable {K : Type} [Field K] {c : K}

/-- A pairing of two vector spaces with two commuting operators is perfect on the elements that the
second operators fix, and the first operators multiply it by `c`. -/
structure IsDualPairing (c : K) {Y X : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)}
    (β : Y →ₗ[K] X →ₗ[K] K) : Prop where
  finite : Module.Finite K (LinearMap.eqLocus (X.ρ (1, .ofAdd 1)) .id)
  map_map (y : Y) (x : X) : β (Y.ρ (.ofAdd 1, 1) y) (X.ρ (.ofAdd 1, 1) x) = c * β y x
  eq_zero_left (y : Y) (hy : Y.ρ (1, .ofAdd 1) y = y)
    (h : ∀ x, X.ρ (1, .ofAdd 1) x = x → β y x = 0) : y = 0
  eq_zero_right (x : X) (hx : X.ρ (1, .ofAdd 1) x = x)
    (h : ∀ y, Y.ρ (1, .ofAdd 1) y = y → β y x = 0) : x = 0

/-- The two operators commute. -/
theorem ρ_comm (X : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)) (x : X) :
    X.ρ (1, .ofAdd 1) (X.ρ (.ofAdd 1, 1) x) = X.ρ (.ofAdd 1, 1) (X.ρ (1, .ofAdd 1) x) :=
  congr($((map_mul X.ρ _ _).symm.trans ((congrArg X.ρ (mul_comm _ _)).trans (map_mul X.ρ _ _))) x)

/-- The eigenvalues of the first operators on the fixed elements of the two spaces belong to each
other. -/
theorem IsDualPairing.hasEigenvaluesIn (hc : c ≠ 0)
    {Y X : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} {β : Y →ₗ[K] X →ₗ[K] K}
    (h : IsDualPairing c β) {B : Set K} (hB : HasEigenvaluesIn B Y) :
    HasEigenvaluesIn {a | ∃ b ∈ B, b * a = c} X := fun a x hx hx' hxa ↦ by
  have := h.finite
  let V := LinearMap.eqLocus (X.ρ (1, .ofAdd 1)) .id
  let W := LinearMap.eqLocus (Y.ρ (1, .ofAdd 1)) .id
  let γ : W →ₗ[K] V →ₗ[K] K := (β.domRestrict W).compl₂ V.subtype
  have : Module.Finite K W := .of_injective γ <| (injective_iff_map_eq_zero γ).2 fun y hy ↦
    Subtype.ext (h.eq_zero_left y.1 y.2 fun x hx ↦ congr($hy ⟨x, hx⟩))
  let g : Module.End K W := (Y.ρ (.ofAdd 1, 1)).restrict fun y (hy : _ = y) ↦
    (ρ_comm Y y).trans (congrArg _ hy)
  have key (y : W) : a * γ (g y) ⟨x, hx'⟩ = c * γ y ⟨x, hx'⟩ := by
    have h₁ := h.map_map y.1 x
    rwa [hxa, map_smul] at h₁
  have ha : a ≠ 0 := fun ha ↦ hx (h.eq_zero_right x hx' fun y hy ↦
    (mul_eq_zero.1 ((key ⟨y, hy⟩).symm.trans (by rw [ha, zero_mul]))).resolve_left hc)
  have hg : ¬ Function.Injective (g - (c / a) • (1 : Module.End K W)) := fun hg ↦ by
    refine hx (h.eq_zero_right x hx' fun y hy ↦ ?_)
    obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 hg ⟨y, hy⟩
    have h₁ : γ ⟨y, hy⟩ ⟨x, hx'⟩ = γ (g z) ⟨x, hx'⟩ - c / a * γ z ⟨x, hx'⟩ := by
      rw [← hz, LinearMap.sub_apply, map_sub, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact h₁.trans (sub_eq_zero.2 (by rw [div_mul_eq_mul_div, ← key z, mul_div_cancel_left₀ _ ha]))
  rw [injective_iff_map_eq_zero] at hg
  push Not at hg
  obtain ⟨y, hy, hy₀⟩ := hg
  exact ⟨c / a, hB _ y.1 (fun h ↦ hy₀ (Subtype.ext h)) y.2
    (congrArg Subtype.val (sub_eq_zero.1 hy)), div_mul_cancel₀ c ha⟩

section

variable {C D : Type*} [Category* C] [Category* D]

/-- The values at `X` of a contravariant functor `E` and a covariant functor `G` are dual to each
other up to the factor `c`, and the maps that an endomorphism of `X` induces are adjoint. -/
def IsDualAt (c : K) (E : C ⥤ (Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ))ᵒᵖ)
    (G : C ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)) (X : C) : Prop :=
  ∃ β : (E.obj X).unop →ₗ[K] G.obj X →ₗ[K] K, IsDualPairing c β ∧
    ∀ (e : X ⟶ X) y x, β ((E.map e).unop.hom y) x = β y ((G.map e).hom x)

variable {E E' : C ⥤ (Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ))ᵒᵖ}
  {G G' : C ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} {X : C}

/-- A map of representations commutes with the operators. -/
theorem hom_ρ {X Y : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} (f : X ⟶ Y) (g) (x : X) :
    f.hom (X.ρ g x) = Y.ρ g (f.hom x) :=
  congr($(f.hom.isIntertwining' g) x)

/-- Direct summands of two dual representations are dual to each other, if the projections to them
are adjoint. -/
theorem IsDualPairing.of_retract {Y X Y' X' : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)}
    {β : Y →ₗ[K] X →ₗ[K] K} (h : IsDualPairing c β) (r : Retract Y' Y) (s : Retract X' X)
    (hrs : ∀ y x, β ((r.r ≫ r.i).hom y) x = β y ((s.r ≫ s.i).hom x)) :
    IsDualPairing c ((β ∘ₗ r.i.hom.toLinearMap).compl₂ s.i.hom.toLinearMap) where
  finite := by
    have := h.finite
    have hs : Function.Injective s.i.hom :=
      Function.LeftInverse.injective (g := s.r.hom) fun v ↦ congr(Rep.Hom.hom $(s.retract) v)
    exact .of_injective (s.i.hom.toLinearMap.restrict (p := LinearMap.eqLocus _ .id)
      (q := LinearMap.eqLocus (X.ρ (1, .ofAdd 1)) .id) fun x (hx : _ = x) ↦
        (hom_ρ s.i _ x).symm.trans (congrArg _ hx)) fun x y h ↦
          Subtype.ext (hs (congrArg Subtype.val h))
  map_map y x := by
    refine Eq.trans ?_ (h.map_map (r.i.hom y) (s.i.hom x))
    exact congrArg₂ (fun y x ↦ β y x) (hom_ρ r.i _ y) (hom_ρ s.i _ x)
  eq_zero_left y hy h' := by
    have hr (v) : r.r.hom (r.i.hom v) = v := congr(Rep.Hom.hom $(r.retract) v)
    refine (hr y).symm.trans ((congrArg r.r.hom (h.eq_zero_left (r.i.hom y)
      ((hom_ρ r.i _ y).symm.trans (congrArg _ hy)) fun x hx ↦ ?_)).trans (map_zero _))
    have h₁ := h' (s.r.hom x) ((hom_ρ s.r _ x).symm.trans (congrArg _ hx))
    refine Eq.trans ?_ ((hrs (r.i.hom y) x).trans h₁)
    exact congrArg (fun y ↦ β (r.i.hom y) x) (hr y).symm
  eq_zero_right x hx h' := by
    have hs (v) : s.r.hom (s.i.hom v) = v := congr(Rep.Hom.hom $(s.retract) v)
    refine (hs x).symm.trans ((congrArg s.r.hom (h.eq_zero_right (s.i.hom x)
      ((hom_ρ s.i _ x).symm.trans (congrArg _ hx)) fun y hy ↦ ?_)).trans (map_zero _))
    have h₁ := h' (r.r.hom y) ((hom_ρ r.r _ y).symm.trans (congrArg _ hy))
    refine Eq.trans ?_ ((hrs y (s.i.hom x)).symm.trans h₁)
    exact congrArg (fun x ↦ β y (s.i.hom x)) (hs x).symm

/-- The eigenvalues of the first operators on the values of two dual functors belong to each other.
-/
theorem IsDualAt.hasEigenvaluesIn (hc : c ≠ 0) (h : IsDualAt c E G X) {B : Set K}
    (hB : HasEigenvaluesIn B (E.obj X).unop) :
    HasEigenvaluesIn {a | ∃ b ∈ B, b * a = c} (G.obj X) :=
  let ⟨_, h, _⟩ := h
  h.hasEigenvaluesIn hc hB

/-- Functors that are isomorphic to dual ones. -/
theorem IsDualAt.of_iso (h : IsDualAt c E G X) (i : E' ≅ E) (j : G' ≅ G) : IsDualAt c E' G' X := by
  obtain ⟨β, h, h'⟩ := h
  refine ⟨_, h.of_retract (.ofIso (i.app X).symm.unop) (.ofIso (j.app X)) fun y x ↦ ?_,
    fun e y x ↦ ?_⟩
  · exact (congrArg (fun y ↦ β y x) congr(Rep.Hom.hom $((i.app X).symm.unop.inv_hom_id) y)).trans
      (congrArg (β y) congr(Rep.Hom.hom $((j.app X).inv_hom_id) x)).symm
  · exact (congrArg (fun y ↦ β y ((j.hom.app X).hom x))
      congr(Rep.Hom.hom $(congrArg Quiver.Hom.unop (i.inv.naturality e).symm) y)).trans
        ((h' e _ _).trans (congrArg (β _) congr(Rep.Hom.hom $(j.hom.naturality e) x).symm))

/-- Functors that are dual at an object are dual at its direct summands. -/
theorem IsDualAt.of_retract (h : IsDualAt c E G X) {Y : C} (r : Retract Y X) :
    IsDualAt c E G Y := by
  obtain ⟨β, h, h'⟩ := h
  have hE {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (y) :
      (E.map (f ≫ g)).unop.hom y = (E.map f).unop.hom ((E.map g).unop.hom y) :=
    congr(Rep.Hom.hom $(congrArg Quiver.Hom.unop (E.map_comp f g)) y)
  have hG {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
      (G.map (f ≫ g)).hom x = (G.map g).hom ((G.map f).hom x) :=
    congr(Rep.Hom.hom $(G.map_comp f g) x)
  let r' : Retract (E.obj Y).unop (E.obj X).unop :=
    { i := (E.map r.r).unop
      r := (E.map r.i).unop
      retract := congrArg Quiver.Hom.unop ((E.map_comp r.i r.r).symm.trans
        ((congrArg E.map r.retract).trans (E.map_id Y))) }
  refine ⟨_, h.of_retract r' (r.map G) fun y x ↦ ?_, fun e y x ↦ ?_⟩
  · exact (congrArg (fun y ↦ β y x) (hE r.r r.i y).symm).trans
      ((h' (r.r ≫ r.i) y x).trans (congrArg (β y) (hG r.r r.i x)))
  · have h₁ : (r.r ≫ e ≫ r.i) ≫ r.r = r.r ≫ e := by simp
    have h₂ : r.i ≫ r.r ≫ e ≫ r.i = e ≫ r.i := by simp
    refine (congrArg (fun y ↦ β y ((G.map r.i).hom x)) ?_).trans
      ((h' (r.r ≫ e ≫ r.i) ((E.map r.r).unop.hom y) ((G.map r.i).hom x)).trans
        (congrArg (β ((E.map r.r).unop.hom y)) ?_))
    · exact (hE _ _ y).symm.trans
        ((congrArg (fun f ↦ (E.map f).unop.hom y) h₁.symm).trans (hE _ _ y))
    · exact (hG _ _ x).symm.trans ((congrArg (fun f ↦ (G.map f).hom x) h₂).trans (hG _ _ x))

/-- Composites of dual functors with a functor. -/
theorem IsDualAt.comp {F : D ⥤ C} {X : D} (h : IsDualAt c E G (F.obj X)) :
    IsDualAt c (F ⋙ E) (F ⋙ G) X := by
  obtain ⟨β, h, h'⟩ := h
  exact ⟨β, h, fun e ↦ h' (F.map e)⟩

/-- Functors are dual at a value of a full functor if the composites with this functor are dual. -/
theorem IsDualAt.of_comp {F : D ⥤ C} [F.Full] {X : D} (h : IsDualAt c (F ⋙ E) (F ⋙ G) X) :
    IsDualAt c E G (F.obj X) := by
  obtain ⟨β, h, h'⟩ := h
  exact ⟨β, h, F.map_surjective.forall.2 h'⟩

/-- Linear functors on an extension of scalars are dual if they are so before the extension. -/
theorem IsDualAt.of_scalarExtension {R : Type*} [CommRing R] [Algebra R K] [Preadditive C]
    [Linear R C] {E : ScalarExtension R K C ⥤ (Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ))ᵒᵖ}
    [E.Additive] (hE : ∀ {X Y} (a : K) (f : X ⟶ Y), (E.map (a • f)).unop = a • (E.map f).unop)
    {G : ScalarExtension R K C ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} [G.Additive]
    [G.Linear K] (h : IsDualAt c (ScalarExtension.of R K C ⋙ E) (ScalarExtension.of R K C ⋙ G) X) :
    IsDualAt c E G ((ScalarExtension.of R K C).obj X) := by
  obtain ⟨β, h, h'⟩ := h
  refine ⟨β, h, fun e y x ↦ ?_⟩
  induction e using ScalarExtension.hom_induction with
  | add f g hf hg =>
    rw [E.map_add, G.map_add]
    exact (β.map_add₂ _ _ _).trans ((congrArg₂ (· + ·) hf hg).trans (map_add (β y) _ _).symm)
  | homMk a f =>
    have h₁ : ScalarExtension.homMk a f = a • (ScalarExtension.of R K C).map f :=
      (congrArg (ScalarExtension.homMk · f) (mul_one a)).symm
    rw [h₁, hE, G.map_smul]
    exact (β.map_smul₂ a _ _).trans ((congrArg (a • ·) (h' f y x)).trans (map_smul (β y) _ _).symm)

end

end WebsterWilliamson
