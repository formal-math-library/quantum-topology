import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FlatModules
import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicHom.TorsionSystem

/-!
# Extensions by the torsion elements of an injective object

Let `M` be an object of an abelian category. The elements that the powers of a number `c` kill form
a projective system with the multiplication by `c` as its transition maps. The system depends on `M`
by a left exact functor, and the derived functors vanish on the divisible objects. If `M` is
injective, then all extensions of systems of flat modules by this system split.

## Main definition

* `WebsterWilliamson.torsionLift`: the map to the system that a sequence of maps gives.

## Main results

* `WebsterWilliamson.isAcyclicClass_torsionSystem`: divisible objects.
* `WebsterWilliamson.exists_retraction_torsionSystem`: extensions of systems of flat modules.
-/

open CategoryTheory Limits Opposite FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {C : Type*} [Category* C] [Abelian C] {c : ℕ}

theorem torsionSystem_hom_ext {V : ℕᵒᵖ ⥤ C} {M : C} {f g : V ⟶ (torsionSystem c).obj M}
    (h : ∀ m, f.app m ≫ (torsionι c m).app M = g.app m ≫ (torsionι c m).app M) : f = g :=
  NatTrans.ext (funext fun m ↦ (cancel_mono ((torsionι c m).app M)).1 (h m))

theorem torsionSystem_map_succ (M : C) (m : ℕ) :
    ((torsionSystem c).obj M).map (homOfLE m.le_succ).op ≫ (torsionι c (op m)).app M =
      c • (torsionι c (op (m + 1))).app M := by
  rw [torsionSystem_map_comp_torsionι]
  simp

section

variable {V : ℕᵒᵖ ⥤ C} {M : C} (r : ∀ m, V.obj (op m) ⟶ M) (hr : ∀ m, c ^ m • r m = 0)
  (hr' : ∀ m, V.map (homOfLE m.le_succ).op ≫ r m = c • r (m + 1))

/-- The map to the system of the torsion elements that a sequence of maps gives. -/
def torsionLift : V ⟶ (torsionSystem c).obj M :=
  .ofOpSequence (fun m ↦ (exists_comp_torsionι_eq (hr m)).choose) fun m ↦
    (cancel_mono ((torsionι c (op m)).app M)).1 (by
      have h (m : ℕ) := (exists_comp_torsionι_eq (hr m)).choose_spec
      rw [Category.assoc, Category.assoc, h, hr', torsionSystem_map_succ, Preadditive.comp_nsmul,
        h])

@[reassoc]
theorem torsionLift_ι (m : ℕ) :
    (torsionLift r hr hr').app (op m) ≫ (torsionι c (op m)).app M = r m :=
  (exists_comp_torsionι_eq (hr m)).choose_spec

/-- The map is an isomorphism, if the `m`-th map is the kernel of `c ^ m`. -/
theorem isIso_torsionLift (h : ∀ m, Mono (r m))
    (h' : ∀ m, ∃ w : r m ≫ (c ^ m • 𝟙 M) = 0, (ShortComplex.mk _ _ w).Exact) :
    IsIso (torsionLift r hr hr') := by
  have hm (m : ℕ) : IsIso ((torsionLift r hr hr').app (op m)) := by
    have : Mono ((torsionLift r hr hr').app (op m)) := by
      have := h m
      exact mono_of_mono_fac (torsionLift_ι r hr hr' m)
    have : Epi ((torsionLift r hr hr').app (op m)) := by
      obtain ⟨w, hE⟩ := h' m
      refine (epi_iff_surjective_up_to_refinements _).2 fun X x ↦ ?_
      obtain ⟨Y, q, hq, y, hy⟩ := hE.exact_up_to_refinements (x ≫ (torsionι c (op m)).app M) (by
        dsimp only
        rw [Preadditive.comp_nsmul, Category.comp_id, ← Preadditive.comp_nsmul, pow_smul_torsionι,
          comp_zero])
      refine ⟨Y, q, hq, y, (cancel_mono ((torsionι c (op m)).app M)).1 ?_⟩
      rw [Category.assoc, Category.assoc, torsionLift_ι]
      exact hy
    exact isIso_of_mono_of_epi _
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun m ↦ hm m.unop

end

theorem torsionSystem_map_ι {M N : C} (f : M ⟶ N) (m : ℕᵒᵖ) :
    ((torsionSystem c).map f).app m ≫ (torsionι c m).app N = (torsionι c m).app M ≫ f :=
  (torsionι c m).naturality f

instance : PreservesFiniteLimits (torsionSystem c : C ⥤ _) := by
  refine (torsionSystem c).preservesFiniteLimits_iff_forall_exact_map_and_mono.2 fun S hS ↦ ?_
  have := hS.mono_f
  refine ⟨exact_of_evaluation fun ⟨m⟩ ↦ (ShortComplex.exact_iff_exact_up_to_refinements _).2
      fun X (x : X ⟶ ((torsionSystem c).obj S.X₂).obj (op m)) hx ↦ ?_,
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun m ↦ mono_of_mono_fac (torsionSystem_map_ι S.f m)⟩
  replace hx : x ≫ ((torsionSystem c).map S.g).app (op m) = 0 := hx
  have h₀ : (x ≫ (torsionι c (op m)).app S.X₂) ≫ S.g = 0 := by
    rw [Category.assoc, ← torsionSystem_map_ι, reassoc_of% hx, zero_comp]
  obtain ⟨y, hy⟩ := exists_comp_torsionι_eq (c := c) (m := m) (f := hS.exact.lift _ h₀)
    ((cancel_mono S.f).1 (by
      rw [Preadditive.nsmul_comp, hS.exact.lift_f, ← Preadditive.comp_nsmul, pow_smul_torsionι,
        comp_zero, zero_comp]))
  refine ⟨X, 𝟙 X, inferInstance, y, (cancel_mono ((torsionι c (op m)).app S.X₂)).1 ?_⟩
  refine (congrArg (· ≫ _) (Category.id_comp x)).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (congrArg (y ≫ ·) (torsionSystem_map_ι S.f (op m)).symm)
  rw [reassoc_of% hy, hS.exact.lift_f]

/-- The derived functors vanish on the divisible objects. -/
theorem isAcyclicClass_torsionSystem
    (hC : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧ Mono (c • 𝟙 P)) :
    (torsionSystem c).IsAcyclicClass fun M : C ↦ Epi (c • 𝟙 M) where
  of_isZero h := h.epi _
  of_injective M _ := (epi_iff_surjective_up_to_refinements _).2 fun X x ↦ by
    obtain ⟨P, p, hp, hP⟩ := hC X
    have h := Injective.comp_factorThru (p ≫ x) (c • 𝟙 P)
    rw [Preadditive.nsmul_comp, Category.id_comp] at h
    exact ⟨P, p, hp, _, by rw [Preadditive.comp_nsmul, Category.comp_id, h]⟩
  of_iso {X Y} e h := by
    have h' : c • 𝟙 Y = e.inv ≫ (c • 𝟙 X) ≫ e.hom := by simp
    rw [h']
    infer_instance
  biprod {X Y} h h' := by
    have e : c • 𝟙 (X ⊞ Y) = biprod.map (c • 𝟙 X) (c • 𝟙 Y) := by ext <;> simp
    rw [e]
    infer_instance
  epi_map hS h := (shortExact_map_torsionSystem hS h).epi_g
  of_shortExact {S} hS _ h := by
    have := hS.epi_g
    exact epi_of_epi_fac (f := S.g) (h := (c • 𝟙 S.X₂) ≫ S.g) (by simp)

section Retraction

variable {S : ShortComplex (ℕᵒᵖ ⥤ C)} (hS : S.ShortExact)
  (h : ∀ m, HasRoots c 1 m (S.X₃.obj (op (m + 1)))) (h' : ∀ m, c ^ m • 𝟙 (S.X₂.obj (op m)) = 0)
  {I : C} [Injective I]

include hS h h' in
/-- One step of a retraction from an extension of a flat system. -/
theorem exists_retraction_step {m : ℕ} {i : S.X₁.obj (op m) ⟶ I} {i' : S.X₁.obj (op (m + 1)) ⟶ I}
    (hi : S.X₁.map (homOfLE m.le_succ).op ≫ i = c • i') {r : S.X₂.obj (op m) ⟶ I}
    (hr : S.f.app (op m) ≫ r = i) : ∃ r' : S.X₂.obj (op (m + 1)) ⟶ I,
      S.f.app (op (m + 1)) ≫ r' = i' ∧ S.X₂.map (homOfLE m.le_succ).op ≫ r = c • r' := by
  have hS' := hS.map_of_exact ((evaluation ℕᵒᵖ C).obj (op (m + 1)))
  let f : S.X₁.obj (op (m + 1)) ⟶ S.X₂.obj (op (m + 1)) := S.f.app (op (m + 1))
  let g : S.X₂.obj (op (m + 1)) ⟶ S.X₃.obj (op (m + 1)) := S.g.app (op (m + 1))
  let t : S.X₂.obj (op (m + 1)) ⟶ S.X₂.obj (op m) := S.X₂.map (homOfLE m.le_succ).op
  let t' : S.X₁.obj (op (m + 1)) ⟶ S.X₁.obj (op m) := S.X₁.map (homOfLE m.le_succ).op
  have hfg : f ≫ g = 0 := congr(($(S.zero)).app (op (m + 1)))
  have := hS'.mono_f
  have : Mono f := hS'.mono_f
  have : Epi g := hS'.epi_g
  have ht : f ≫ t = t' ≫ S.f.app (op m) := (S.f.naturality _).symm
  let a : S.X₁.obj (op (m + 1)) ⊞ S.X₂.obj (op (m + 1)) ⟶ S.X₂.obj (op (m + 1)) :=
    biprod.desc f (c • 𝟙 _)
  have key {Z : C} (x : Z ⟶ S.X₁.obj (op (m + 1))) (y : Z ⟶ S.X₂.obj (op (m + 1)))
      (hxy : x ≫ f + c • y = 0) : x ≫ i' + y ≫ t ≫ r = 0 := by
    obtain ⟨Z₁, q₁, _, v, hv⟩ := h m (y ≫ g) (by
      rw [pow_one, ← Preadditive.nsmul_comp, eq_neg_of_add_eq_zero_right hxy, Preadditive.neg_comp,
        Category.assoc, hfg, comp_zero, neg_zero])
    obtain ⟨Z₂, q₂, _, y', hy'⟩ := surjective_up_to_refinements_of_epi g v
    have h₀ : (q₂ ≫ q₁ ≫ y - c ^ m • y') ≫ g = 0 := by
      rw [Preadditive.sub_comp, Preadditive.nsmul_comp, Category.assoc, Category.assoc, hv,
        Preadditive.comp_nsmul, hy', sub_self]
    obtain ⟨x', hx'⟩ : ∃ x', x' ≫ f = q₂ ≫ q₁ ≫ y - c ^ m • y' :=
      ⟨hS'.exact.lift _ h₀, hS'.exact.lift_f _ h₀⟩
    have hy : q₂ ≫ q₁ ≫ y = x' ≫ f + c ^ m • y' := by rw [hx', sub_add_cancel]
    have hY (n : ℕ) {W : C} (w : W ⟶ S.X₂.obj (op n)) : c ^ n • w = 0 := by
      rw [← Category.comp_id w, ← Preadditive.comp_nsmul, h', comp_zero]
    have h₁ : q₂ ≫ q₁ ≫ y ≫ t ≫ r = c • x' ≫ i' := by
      have h₂ : q₂ ≫ q₁ ≫ y ≫ t = x' ≫ t' ≫ S.f.app (op m) := by
        rw [← ht, ← Category.assoc x', ← add_zero ((x' ≫ f) ≫ t), ← hY m (y' ≫ t),
          ← Preadditive.nsmul_comp, ← Preadditive.add_comp, ← hy, Category.assoc, Category.assoc]
      have h₃ := congrArg (· ≫ r) h₂
      simp only [Category.assoc] at h₃
      rw [h₃, hr, hi, Preadditive.comp_nsmul]
    have h₂ : q₂ ≫ q₁ ≫ x = -(c • x') := (cancel_mono f).1 (by
      rw [Preadditive.neg_comp, Preadditive.nsmul_comp, Category.assoc, Category.assoc,
        eq_neg_of_add_eq_zero_left hxy, Preadditive.comp_neg, Preadditive.comp_neg,
        Preadditive.comp_nsmul, Preadditive.comp_nsmul, hy, smul_add, smul_smul, ← pow_succ',
        hY, add_zero])
    have h₃ : q₂ ≫ q₁ ≫ x ≫ i' = -(c • x' ≫ i') := by
      rw [← Category.assoc q₁, ← Category.assoc q₂, h₂, Preadditive.neg_comp,
        Preadditive.nsmul_comp]
    rw [← cancel_epi q₁, ← cancel_epi q₂, Preadditive.comp_add, Preadditive.comp_add, h₁, h₃,
      neg_add_cancel, comp_zero, comp_zero]
  have hE : (ShortComplex.mk (kernel.ι a) a (kernel.condition a)).Exact :=
    ShortComplex.exact_kernel a
  let φ : S.X₁.obj (op (m + 1)) ⊞ S.X₂.obj (op (m + 1)) ⟶ I := biprod.desc i' (t ≫ r)
  have ha : a = biprod.fst ≫ f + c • biprod.snd := by simp [a, biprod.desc_eq]
  have hφ' : φ = biprod.fst ≫ i' + biprod.snd ≫ t ≫ r := biprod.desc_eq ..
  have hφ : kernel.ι a ≫ φ = 0 := by
    have h₀ : kernel.ι a ≫ (biprod.fst ≫ f + c • biprod.snd) = 0 := ha ▸ kernel.condition a
    rw [hφ', Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
    exact key _ _ (by simpa using h₀)
  have h₁ := hE.comp_descToInjective φ hφ
  refine ⟨hE.descToInjective φ hφ, ?_, ?_⟩
  · have := congrArg (biprod.inl ≫ ·) h₁
    simpa [a, φ] using this
  · have := congrArg (biprod.inr ≫ ·) h₁
    simpa [a, φ] using this.symm

include hS h h' in
/-- An extension of a system of flat modules by the torsion elements of an injective object
splits. -/
theorem exists_retraction_torsionSystem (e : S.X₁ ≅ (torsionSystem c).obj I) :
    ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 _ := by
  let i (m : ℕ) : S.X₁.obj (op m) ⟶ I := e.hom.app (op m) ≫ (torsionι c (op m)).app I
  have hi (m : ℕ) : S.X₁.map (homOfLE m.le_succ).op ≫ i m = c • i (m + 1) := by
    rw [← Category.assoc, e.hom.naturality, Category.assoc, torsionSystem_map_succ,
      Preadditive.comp_nsmul]
  have hi₀ : i 0 = 0 := by
    have h₀ : (torsionι c (op 0)).app I = 0 := by simpa using pow_smul_torsionι (c := c) 0 I
    exact (congrArg (_ ≫ ·) h₀).trans comp_zero
  let R (m : ℕ) : {r : S.X₂.obj (op m) ⟶ I // S.f.app (op m) ≫ r = i m} := by
    induction m with
    | zero => exact ⟨0, comp_zero.trans hi₀.symm⟩
    | succ m r =>
      exact ⟨_, (exists_retraction_step hS h h' (hi m) r.2).choose_spec.1⟩
  have hR (m : ℕ) : S.X₂.map (homOfLE m.le_succ).op ≫ (R m).1 = c • (R (m + 1)).1 :=
    (exists_retraction_step hS h h' (hi m) (R m).2).choose_spec.2
  have hR' (m : ℕ) : c ^ m • (R m).1 = 0 := by
    rw [← Category.id_comp (R m).1, ← Preadditive.nsmul_comp, h', zero_comp]
  refine ⟨torsionLift (fun m ↦ (R m).1) hR' hR ≫ e.inv, ?_⟩
  have h₁ : S.f ≫ torsionLift (fun m ↦ (R m).1) hR' hR = e.hom := torsionSystem_hom_ext fun ⟨m⟩ ↦ by
    rw [NatTrans.comp_app, Category.assoc, torsionLift_ι, (R m).2]
  rw [reassoc_of% h₁, e.hom_inv_id]

end Retraction

end WebsterWilliamson
