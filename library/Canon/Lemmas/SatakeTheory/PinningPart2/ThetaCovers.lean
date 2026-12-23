import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Transporting composites of extensions along covers

Let a class of objects be covered by objects on which a functor `Γ` is bijective on maps and takes
projective values, and let `Ψ` be exact. A natural comparison `Ext^c(Ψ M, O) → Hom(Γ M, N)` then
relates `Ext^{c+j}(Ψ M, O)` with `Ext^j(Γ M, N)`, and an extension `w` of objects of the class has
a counterpart `w'` such that `w' ; y ≠ 0` forces `Ψ w ; x ≠ 0` for related `x` and `y`. This
carries composites from sheaves of D-modules on a chart to modules over the operators.

## Main results

* `SatakeTheory.CoverTransport.exists_transport`: the counterpart of a class.
-/

universe w w' w'' v v' v'' u u' u''

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

noncomputable section

namespace SatakeTheory

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [HasExt.{w} 𝒞]
  {𝒟 : Type u'} [Category.{v'} 𝒟] [Abelian 𝒟] [HasExt.{w'} 𝒟]

/-- A class of objects covered by objects on which `Γ` is bijective on maps and has projective
values. -/
structure CoverTransport (Γ : 𝒞 ⥤ 𝒟) [Γ.Additive] where
  /-- The class. -/
  class' : ObjectProperty 𝒞
  /-- The covering objects. -/
  generator : ObjectProperty 𝒞
  bijective_map : ∀ F, generator F → ∀ M, Function.Bijective (Γ.map : (F ⟶ M) → _)
  projective : ∀ F, generator F → Projective (Γ.obj F)
  cover : ∀ M, class' M → ∃ (K F : 𝒞) (ι : K ⟶ F) (p : F ⟶ M) (w : ι ≫ p = 0),
    generator F ∧ class' K ∧ (ShortComplex.mk ι p w).ShortExact ∧
      ((ShortComplex.mk ι p w).map Γ).ShortExact

namespace CoverTransport

variable {Γ : 𝒞 ⥤ 𝒟} [Γ.Additive] (T : CoverTransport Γ)

omit [HasExt.{w} 𝒞] [HasExt.{w'} 𝒟] in
/-- A map between covered objects lifts to their covers. -/
theorem exists_lift {S S' : ShortComplex 𝒞} (hF : T.generator S.X₂) (hS' : S'.ShortExact)
    (hΓ' : (S'.map Γ).ShortExact) (f : S.X₃ ⟶ S'.X₃) : ∃ τ : S ⟶ S', τ.τ₃ = f := by
  have := T.projective _ hF
  have : Epi (Γ.map S'.g) := hΓ'.epi_g
  obtain ⟨g, hg⟩ := (T.bijective_map _ hF S'.X₂).2
    (Projective.factorThru (Γ.map S.g ≫ Γ.map f) (Γ.map S'.g))
  have hgp : g ≫ S'.g = S.g ≫ f := (T.bijective_map _ hF _).1 (by
    rw [Γ.map_comp, hg, Projective.factorThru_comp, Γ.map_comp])
  have := hS'.mono_f
  have hzero : (S.f ≫ g) ≫ S'.g = 0 := by rw [Category.assoc, hgp, S.zero_assoc, zero_comp]
  exact ⟨{ τ₁ := hS'.exact.lift (S.f ≫ g) hzero
           τ₂ := g
           τ₃ := f
           comm₁₂ := hS'.exact.lift_f _ hzero
           comm₂₃ := hgp }, rfl⟩

omit [HasExt.{w} 𝒞] [HasExt.{w'} 𝒟] in
/-- A map out of a member of the class is zero when its image is. -/
theorem map_eq_zero {M A : 𝒞} (hM : T.class' M) (f : M ⟶ A) (hf : Γ.map f = 0) : f = 0 := by
  obtain ⟨K, F, ι, p, w, hF, -, hS, -⟩ := T.cover M hM
  have : Epi p := hS.epi_g
  exact zero_of_epi_comp p ((T.bijective_map F hF A).1 (by rw [Γ.map_comp, hf, comp_zero,
    Γ.map_zero]))

variable {ℰ : Type u''} [Category.{v''} ℰ] [Abelian ℰ] [HasExt.{w''} ℰ] (Ψ : 𝒞 ⥤ ℰ) [Ψ.Additive]
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] {O : ℰ} {N : 𝒟} {c : ℕ}
  (θ : ∀ M, Ext (Ψ.obj M) O c →+ (Γ.obj M ⟶ N))

/-- Classes in degree `c + j` and `j` that are connected along covers. -/
inductive Rel : ∀ (j : ℕ) (M : 𝒞), Ext (Ψ.obj M) O (c + j) → Ext (Γ.obj M) N j → Prop
  | zero {M : 𝒞} (hM : T.class' M) (x : Ext (Ψ.obj M) O c) : Rel 0 M x (Ext.mk₀ (θ M x))
  | succ {j : ℕ} {K F M : 𝒞} (ι : K ⟶ F) (p : F ⟶ M) (w : ι ≫ p = 0) (hF : T.generator F)
      (hM : T.class' M) (hK : T.class' K) (hS : (ShortComplex.mk ι p w).ShortExact)
      (hΓ : ((ShortComplex.mk ι p w).map Γ).ShortExact) {x : Ext (Ψ.obj K) O (c + j)}
      {y : Ext (Γ.obj K) N j} (h : Rel j K x y) :
      Rel (j + 1) M ((hS.map_of_exact Ψ).extClass.comp x (by omega))
        (hΓ.extClass.comp y (add_comm 1 j))

variable {T Ψ θ}
  (hθ : ∀ {M M' : 𝒞} (f : M ⟶ M') (x : Ext (Ψ.obj M') O c),
    θ M ((Ext.mk₀ (Ψ.map f)).comp x (zero_add c)) = Γ.map f ≫ θ M' x)
  (hθs : ∀ M, T.class' M → Function.Surjective (θ M))
  (hzero : ∀ F, T.generator F → ∀ q, c < q → Subsingleton (Ext (Ψ.obj F) O q))

omit [HasExt.{w} 𝒞] in
include hθs in
/-- Every class of the modules is related to one of the sheaves. -/
theorem exists_rel : ∀ (j : ℕ) (M : 𝒞), T.class' M → ∀ y : Ext (Γ.obj M) N j,
    ∃ x, T.Rel Ψ θ j M x y := by
  intro j
  induction j with
  | zero =>
    intro M hM y
    obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨x, rfl⟩ := hθs M hM h
    exact ⟨x, .zero hM x⟩
  | succ j ih =>
    intro M hM y
    obtain ⟨K, F, ι, p, w, hF, hK, hS, hΓ⟩ := T.cover M hM
    have : Projective ((ShortComplex.mk ι p w).map Γ).X₂ := T.projective F hF
    obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hΓ N y
      (Ext.eq_zero_of_projective _) (add_comm 1 j)
    obtain ⟨x, hx⟩ := ih K hK z
    exact ⟨_, .succ ι p w hF hM hK hS hΓ hx⟩

omit [HasExt.{w} 𝒞] in
include hθ hzero in
/-- A class related to zero is zero. -/
theorem Rel.eq_zero {j : ℕ} {M : 𝒞} {x : Ext (Ψ.obj M) O (c + j)} {y : Ext (Γ.obj M) N j}
    (h : T.Rel Ψ θ j M x y) (hx : x = 0) : y = 0 := by
  induction h with
  | zero hM x => exact (congrArg (fun z => Ext.mk₀ (θ _ z)) hx).trans (by simp)
  | @succ j K F M ι p w hF hM hK hS hΓ x y h ih =>
    obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact Ψ) O x (by omega) hx
    cases h with
    | zero _ x =>
      have hx' : θ K x = Γ.map ι ≫ θ F u := (congrArg (θ K) hu.symm).trans (hθ ι u)
      rw [hx', ← Ext.mk₀_comp_mk₀]
      exact hΓ.extClass_comp_assoc _
    | @succ j =>
      have hu0 : u = 0 := (hzero F hF (c + (j + 1)) (by omega)).elim _ _
      exact (congrArg (fun z => hΓ.extClass.comp z (add_comm 1 (j + 1)))
        (ih (by rw [← hu, hu0]; exact Ext.comp_zero _ _ _ _ _))).trans (Ext.comp_zero _ _ _ _ _)

omit [HasExt.{w} 𝒞] in
include hθ in
/-- Related classes pull back along maps. -/
theorem Rel.pullback : ∀ {j : ℕ} {M' : 𝒞} {x : Ext (Ψ.obj M') O (c + j)}
    {y : Ext (Γ.obj M') N j}, T.Rel Ψ θ j M' x y → ∀ {M : 𝒞}, T.class' M → ∀ f : M ⟶ M',
      T.Rel Ψ θ j M ((Ext.mk₀ (Ψ.map f)).comp x (zero_add _))
        ((Ext.mk₀ (Γ.map f)).comp y (zero_add j)) := by
  intro j M' x y h
  induction h with
  | zero hM' x =>
    intro M hM f
    rw [Ext.mk₀_comp_mk₀, ← hθ]
    exact .zero hM _
  | @succ j K' F' M' ι' p' w' hF' hM' hK' hS' hΓ' x y h ih =>
    intro M hM f
    obtain ⟨K, F, ι, p, w, hF, hK, hS, hΓ⟩ := T.cover M hM
    obtain ⟨τ, hτ⟩ := T.exists_lift (S := ShortComplex.mk ι p w)
      (S' := ShortComplex.mk ι' p' w') hF hS' hΓ' f
    have h₁ := (hS.map_of_exact Ψ).extClass_naturality (hS'.map_of_exact Ψ)
      (Ψ.mapShortComplex.map τ)
    have h₂ := hΓ.extClass_naturality hΓ' (Γ.mapShortComplex.map τ)
    simp only [Functor.mapShortComplex_map_τ₁, Functor.mapShortComplex_map_τ₃, hτ] at h₁ h₂
    have eX : (Ext.mk₀ (Ψ.map f)).comp ((hS'.map_of_exact Ψ).extClass.comp x
          (show 1 + (c + j) = c + (j + 1) by omega)) (zero_add _) =
        (hS.map_of_exact Ψ).extClass.comp ((Ext.mk₀ (Ψ.map τ.τ₁)).comp x (zero_add _))
          (show 1 + (c + j) = c + (j + 1) by omega) :=
      (Ext.comp_assoc (Ext.mk₀ (Ψ.map f)) (hS'.map_of_exact Ψ).extClass x (zero_add 1)
        (show 1 + (c + j) = c + (j + 1) by omega) (by omega)).symm.trans
        ((congrArg (fun z => Ext.comp z x (show 1 + (c + j) = c + (j + 1) by omega)) h₁.symm).trans
          (Ext.comp_assoc_of_second_deg_zero _ _ _ _))
    have eY : (Ext.mk₀ (Γ.map f)).comp (hΓ'.extClass.comp y (add_comm 1 j)) (zero_add _) =
        hΓ.extClass.comp ((Ext.mk₀ (Γ.map τ.τ₁)).comp y (zero_add _)) (add_comm 1 j) :=
      (Ext.comp_assoc (Ext.mk₀ (Γ.map f)) hΓ'.extClass y (zero_add 1) (add_comm 1 j)
        (by omega)).symm.trans
        ((congrArg (fun z => Ext.comp z y (add_comm 1 j)) h₂.symm).trans
          (Ext.comp_assoc_of_second_deg_zero _ _ _ _))
    rw [eX, eY]
    exact .succ ι p w hF hM hK hS hΓ (ih hK τ.τ₁)

include hθ hzero in
/-- **The counterpart of a class**: if composition with it kills nothing among the modules, it
does not kill the related class of sheaves. -/
theorem exists_transport {A : 𝒞}
    (hA : ∀ F, T.generator F → ∀ i, Subsingleton (Ext F A (i + 1))) :
    ∀ (s : ℕ) (M : 𝒞), T.class' M → ∀ w : Ext M A s, ∃ w' : Ext (Γ.obj M) (Γ.obj A) s,
      (w ≠ 0 → w' ≠ 0) ∧ ∀ (r n : ℕ) (hn : s + r = n) (x : Ext (Ψ.obj A) O (c + r))
        (y : Ext (Γ.obj A) N r), T.Rel Ψ θ r A x y → w'.comp y hn ≠ 0 →
          (w.mapExactFunctor Ψ).comp x (show s + (c + r) = c + n by omega) ≠ 0 := by
  suffices H : ∀ (s : ℕ) (M : 𝒞), T.class' M → ∀ w : Ext M A s, ∃ w' : Ext (Γ.obj M) (Γ.obj A) s,
      ((w' = 0 → w = 0) ∧ ∀ (F : 𝒞) (ι : M ⟶ F), T.generator F → ∀ u : Ext (Γ.obj F) (Γ.obj A) s,
          (Ext.mk₀ (Γ.map ι)).comp u (zero_add s) = w' →
            ∃ u', (Ext.mk₀ ι).comp u' (zero_add s) = w) ∧
        ∀ (r n : ℕ) (hn : s + r = n) (x : Ext (Ψ.obj A) O (c + r))
          (y : Ext (Γ.obj A) N r), T.Rel Ψ θ r A x y →
          T.Rel Ψ θ n M ((w.mapExactFunctor Ψ).comp x (show s + (c + r) = c + n by omega))
            (w'.comp y hn) from fun s M hM w => by
    obtain ⟨w', h₁, h₂⟩ := H s M hM w
    exact ⟨w', fun hw h0 => hw (h₁.1 h0),
      fun r n hn x y h hy h0 => hy ((h₂ r n hn x y h).eq_zero hθ hzero h0)⟩
  intro s
  induction s with
  | zero =>
    intro M hM w
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 w
    refine ⟨Ext.mk₀ (Γ.map f), ⟨fun h0 => ?_, fun F ι hF u hu => ?_⟩, fun r n hn x y h => ?_⟩
    · rw [T.map_eq_zero hM f ((Ext.mk₀_bijective _ _).1 (by rw [h0, Ext.mk₀_zero])),
        Ext.mk₀_zero]
    · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 u
      obtain ⟨h, rfl⟩ := (T.bijective_map F hF A).2 g
      rw [Ext.mk₀_comp_mk₀, ← Γ.map_comp] at hu
      have hm : Γ.map (ι ≫ h) = Γ.map f := (Ext.mk₀_bijective _ _).1 hu
      refine ⟨Ext.mk₀ h, ?_⟩
      rw [Ext.mk₀_comp_mk₀,
        sub_eq_zero.1 (T.map_eq_zero hM (ι ≫ h - f) (by rw [Γ.map_sub, hm, sub_self]))]
    · obtain rfl : r = n := by omega
      rw [Ext.mapExactFunctor_mk₀]
      exact h.pullback hθ hM f
  | succ s ih =>
    intro M hM w
    obtain ⟨K, F, ι, p, wz, hF, hK, hS, hΓ⟩ := T.cover M hM
    have := hA F hF s
    obtain ⟨w₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS A w (Subsingleton.elim _ _)
      (add_comm 1 s)
    obtain ⟨w₁', ⟨-, hlift⟩, hrel⟩ := ih K hK w₁
    have hzero' : hΓ.extClass.comp w₁' (add_comm 1 s) = 0 →
        hS.extClass.comp w₁ (add_comm 1 s) = 0 := fun h0 => by
      obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₁ hΓ (Γ.obj A) w₁' (add_comm 1 s) h0
      obtain ⟨u', rfl⟩ := hlift F ι hF u hu
      exact hS.extClass_comp_assoc _
    refine ⟨hΓ.extClass.comp w₁' (add_comm 1 s), ⟨hzero', fun F₁ ι₁ hF₁ u hu => ?_⟩,
      fun r n hn x y h => ?_⟩
    · have := T.projective F₁ hF₁
      rw [Ext.eq_zero_of_projective u, Ext.comp_zero] at hu
      exact ⟨0, (Ext.comp_zero _ _ _ _ _).trans (hzero' hu.symm).symm⟩
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨s + r, by omega⟩
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
      have eX := Ext.comp_assoc (hS.map_of_exact Ψ).extClass (w₁.mapExactFunctor Ψ) x
        (add_comm 1 s) (show s + (c + r) = c + n by omega) (a := c + (n + 1)) (by omega)
      have eY := Ext.comp_assoc hΓ.extClass w₁' y (add_comm 1 s) (show s + r = n by omega)
        (a := n + 1) (by omega)
      refine (congrArg₂ (T.Rel Ψ θ (n + 1) M) eX eY).mpr ?_
      exact .succ ι p wz hF hM hK hS hΓ (hrel r n (by omega) x y h)

end CoverTransport

end SatakeTheory

end
