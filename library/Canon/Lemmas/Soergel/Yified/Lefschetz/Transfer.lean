import Canon.Lemmas.Soergel.Yified.Lefschetz.Algebra
import Canon.Lemmas.Soergel.Yified.RegularPair

/-!
# Transporting the Lefschetz property between complexes

A surjective chain map with acyclic kernel is bijective on homology, an equivariant chain map of
graded complexes that is bijective on homology transports the Lefschetz property in both
directions, the property does not depend on the sign of the differential, and the doublet of a
complex with a Lefschetz operator is Lefschetz.

## Main results

* `Soergel.OperatorHomology.bijective_map_of_acyclic`, `isLefschetz_iff_of_bijective`.
* `Soergel.OperatorHomology.isLefschetz_of_neg`, `isLefschetz_doublet`.
-/

noncomputable section

namespace Soergel.OperatorHomology

section Acyclic

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] {D : Module.End R V} {E : Module.End R W}

/-- A surjective chain map whose kernel is acyclic is bijective on homology. -/
theorem bijective_map_of_acyclic {f : V →ₗ[R] W} (h : E ∘ₗ f = f ∘ₗ D)
    (hf : Function.Surjective f) (hDD : D * D = 0)
    (hker : ∀ v, f v = 0 → D v = 0 → ∃ u, f u = 0 ∧ D u = v) :
    Function.Bijective (map f h) := by
  have hfD : ∀ v, f (D v) = E (f v) := fun v => (LinearMap.congr_fun h v).symm
  have hD2 : ∀ v, D (D v) = 0 := fun v => LinearMap.congr_fun hDD v
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
      obtain ⟨s, rfl⟩ := hf t
      have ht : E (f s) = f v.1 := ht
      obtain ⟨u, -, hu⟩ := hker (v.1 - D s) (by rw [map_sub, hfD, ht, sub_self])
        (by rw [map_sub, LinearMap.mem_ker.mp v.2, hD2, sub_zero])
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ⟨u + s, by rw [map_add, hu, sub_add_cancel]; rfl⟩
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      obtain ⟨v, hv⟩ := hf w.1
      obtain ⟨u, hu, hDu⟩ := hker (D v) (by rw [hfD, hv, LinearMap.mem_ker.mp w.2]) (hD2 v)
      refine ⟨Submodule.Quotient.mk ⟨v - u, by rw [LinearMap.mem_ker, map_sub, hDu, sub_self]⟩,
        ?_⟩
      exact congrArg Submodule.Quotient.mk
        (Subtype.ext (show f (v - u) = w.1 by rw [map_sub, hu, sub_zero, hv]))

end Acyclic

variable {k : Type} [CommRing k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {D : Module.End k V} {E : Module.End k W} {F : Module.End k V}
  {G : Module.End k W} {P : ℤ → ℤ → ℤ → Submodule k V} {Q : ℤ → ℤ → ℤ → Submodule k W} {γ : ℤ}

/-- An equivariant graded chain map that is bijective on homology transports the Lefschetz
property in both directions. -/
theorem isLefschetz_iff_of_bijective
    (hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2)
    (hQ : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => Q p.1 p.2.1 p.2.2)
    (hD : ∀ a j b v, v ∈ P a j b → D v ∈ P a j (b + 1))
    (hE : ∀ a j b v, v ∈ Q a j b → E v ∈ Q a j (b + 1)) {f : V →ₗ[k] W}
    (hfP : ∀ a j b v, v ∈ P a j b → f v ∈ Q a j b) (h : E ∘ₗ f = f ∘ₗ D)
    (hb : Function.Bijective (map f h)) (hF : Commute D F) (hG : Commute E G)
    (hFG : G ∘ₗ f = f ∘ₗ F) :
    IsLefschetz (act F hF) (piece D P) γ ↔ IsLefschetz (act G hG) (piece E Q) γ := by
  set e := LinearEquiv.ofBijective (map f h) hb
  have hmap : ∀ a j b, (piece D P a j b).map e.toLinearMap = piece E Q a j b := fun a j b =>
    Internal.map_eq_of_surjective _
      (Internal.isInternal_operatorHomology _ hP D (Equiv.addRight ((0, 0, 1) : ℤ × ℤ × ℤ))
        fun p v hv => by simpa using hD p.1 p.2.1 p.2.2 v hv) _
      (Internal.isInternal_operatorHomology _ hQ E (Equiv.addRight ((0, 0, 1) : ℤ × ℤ × ℤ))
        fun p v hv => by simpa using hE p.1 p.2.1 p.2.2 v hv)
      (map f h) (fun p z hz => by
        obtain ⟨v, hv, rfl⟩ := hz
        exact ⟨_, hfP _ _ _ v.1 hv, rfl⟩) hb.2 (a, j, b)
  have he : e.toLinearMap ∘ₗ act F hF = act G hG ∘ₗ e.toLinearMap :=
    (map_comp_act f h hF hG hFG).symm
  refine ⟨fun hV => hV.congr e he hmap, fun hW => hW.congr e.symm ?_ fun a j b => ?_⟩
  · refine LinearMap.ext fun z => e.injective ?_
    have := LinearMap.congr_fun he (e.symm z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm
  · rw [← hmap, ← Submodule.map_comp]
    exact (congrArg (fun g => (piece D P a j b).map g) (LinearMap.ext e.symm_apply_apply)).trans
      (Submodule.map_id _)

/-- The differential of a cone has tridegree `(0, 0, 1)`. -/
theorem coneEnd_mem_prod {φ : V →ₗ[k] W}
    (hD : ∀ a j b v, v ∈ P a j b → D v ∈ P a j (b + 1))
    (hE : ∀ a j b v, v ∈ Q a j b → E v ∈ Q a j (b + 1))
    (hφ : ∀ a j b v, v ∈ P a j b → φ v ∈ Q a j b) :
    ∀ a j b v, v ∈ (P a j (b + 1)).prod (Q a j b) →
      coneEnd D φ (-E) v ∈ (P a j (b + 1 + 1)).prod (Q a j (b + 1)) :=
  fun a j b v hv => ⟨hD a j (b + 1) v.1 hv.1,
    add_mem (hφ a j (b + 1) v.1 hv.1) (neg_mem (hE a j b v.2 hv.2))⟩

/-- The Lefschetz property does not depend on the sign of the differential. -/
theorem isLefschetz_of_neg (hF : Commute D F)
    (h : IsLefschetz (act F hF.neg_left) (piece (-D) P) γ) :
    IsLefschetz (act F hF) (piece D P) γ := by
  have hk : LinearMap.ker (-D) = LinearMap.ker D := Submodule.ext fun v => by simp
  let ψ : ↥(LinearMap.ker (-D)) ≃ₗ[k] ↥(LinearMap.ker D) := LinearEquiv.ofEq _ _ hk
  have hr : ((LinearMap.range (-D)).submoduleOf (LinearMap.ker (-D))).map ψ.toLinearMap =
      (LinearMap.range D).submoduleOf (LinearMap.ker D) := by
    ext ⟨v, hv⟩
    constructor
    · rintro ⟨⟨w, hw⟩, ⟨t, ht⟩, he⟩
      have he : w = v := congrArg Subtype.val he
      exact ⟨-t, (by simpa using ht : D (-t) = w).trans he⟩
    · rintro ⟨t, ht⟩
      exact ⟨⟨v, hk ▸ hv⟩, ⟨-t, by simpa using ht⟩, rfl⟩
  refine h.congr (Submodule.Quotient.equiv _ _ ψ hr) ?_ fun a j b => ?_
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun v => rfl)
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨ψ v, hv, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨Submodule.Quotient.mk (ψ.symm v), ⟨_, hv, rfl⟩, rfl⟩

end Soergel.OperatorHomology

namespace Soergel.OperatorHomology

variable {k : Type} [Field k] [CharZero k] {V : Type} [AddCommGroup V] [Module k V]
  {D F : Module.End k V} {P : ℤ → ℤ → ℤ → Submodule k V} {γ : ℤ}

/-- The doublet of a complex with a Lefschetz operator is Lefschetz. -/
theorem isLefschetz_doublet {hF : Commute D F}
    (h : IsLefschetz (act F hF) (piece D P) γ) {c : k} (hc : c ≠ 0)
    (hFd : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2))
    (hT : Commute (D.prodMap D) (coneEnd F (c • (LinearMap.id : V →ₗ[k] V)) F)) :
    IsLefschetz (act _ hT)
      (piece (D.prodMap D) fun a j b => (P (a + 2) j (b - 1)).prod (P (a - 2) j (b + 1))) γ := by
  let p₁ := map (D := D.prodMap D) (E := D) (LinearMap.fst k V V) (LinearMap.ext fun _ => rfl)
  let p₂ := map (D := D.prodMap D) (E := D) (LinearMap.snd k V V) (LinearMap.ext fun _ => rfl)
  have hb : Function.Bijective (p₁.prod p₂) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      induction z using Submodule.Quotient.induction_on with
      | H v =>
        obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.mp hz
        obtain ⟨t₁, ht₁⟩ := (Submodule.Quotient.mk_eq_zero _).mp h₁
        obtain ⟨t₂, ht₂⟩ := (Submodule.Quotient.mk_eq_zero _).mp h₂
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨(t₁, t₂), Prod.ext ht₁ ht₂⟩
    · rintro ⟨z₁, z₂⟩
      obtain ⟨v₁, rfl⟩ := Submodule.mkQ_surjective _ z₁
      obtain ⟨v₂, rfl⟩ := Submodule.mkQ_surjective _ z₂
      exact ⟨Submodule.Quotient.mk ⟨(v₁.1, v₂.1),
        LinearMap.mem_ker.mpr (Prod.ext (LinearMap.mem_ker.mp v₁.2) (LinearMap.mem_ker.mp v₂.2))⟩,
        rfl⟩
  set e := LinearEquiv.ofBijective _ hb
  have he : ∀ z, e (act _ hT z) = coneEnd (act F hF)
      (c • (LinearMap.id : OperatorHomology D →ₗ[k] OperatorHomology D)) (act F hF) (e z) :=
    fun z => by
      induction z using Submodule.Quotient.induction_on with
      | H v => rfl
  have hinv : ∀ z, e.symm (coneEnd (act F hF)
      (c • (LinearMap.id : OperatorHomology D →ₗ[k] OperatorHomology D)) (act F hF) z) =
      act _ hT (e.symm z) := fun z => by
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  refine (h.doublet hc (act_mem_piece hF hFd)).congr e.symm (LinearMap.ext hinv) fun a j b => ?_
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨_, _⟩, ⟨⟨v₁, h₁, rfl⟩, ⟨v₂, h₂, rfl⟩⟩, rfl⟩
    refine ⟨⟨(v₁.1, v₂.1), LinearMap.mem_ker.mpr
      (Prod.ext (LinearMap.mem_ker.mp v₁.2) (LinearMap.mem_ker.mp v₂.2))⟩, ⟨h₁, h₂⟩, ?_⟩
    rw [LinearEquiv.coe_coe, eq_comm, LinearEquiv.symm_apply_eq]
    rfl
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨e (Submodule.Quotient.mk v), ⟨⟨_, hv.1, rfl⟩, ⟨_, hv.2, rfl⟩⟩, e.symm_apply_apply _⟩

end Soergel.OperatorHomology
