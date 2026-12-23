import Canon.Lemmas.MainEquivalence.VacuumCharacter.LineValues
import Canon.Lemmas.MainEquivalence.VacuumCharacter.Splitting
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Affine
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.AssociatedBundle
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionMultiple

/-!
# The extension class of a point in terms of its transition

Let `F` be a torus bundle on a scheme with sections on two affine charts, and `W` an extension of
`O` by the line `L_α` of `F`. A point of `Bun_N` with fixed torus bundle `F` has sections over these
of `F` on the charts, which differ by a point `b` of `B` on the overlap. If its extension is `r`
times `W`, then `r` is given by the value at `b` of the coordinate of the root `α`, up to Čech
differences.

## Main results

* `LanglandsStatement.exists_transition_coordinate`: the multiple `r` and the transition `b`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands HopfAlgebra BunUnipotent BunUnipotent.Cospan
open BeilinsonDrinfeldGrassmannian
open scoped TensorProduct

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C}

section Value

variable (A : BunUnipotentPoint P C F) {B : CommAlgCat.{u} k}
  {x : affineBase B ⟶ A.borel.torsor.tot} {U : C.left.Opens}
  (e : ⊤ ≤ x.left ⁻¹ᵁ (A.borel.torsor.proj.left ⁻¹ᵁ preimageOpen A U))

omit e in
/-- A point of the bundle of a point over an open. -/
theorem le_preimageOpen {u : affineBase B ⟶ C} (hu : x ≫ A.borel.torsor.proj ≫ fst C _ = u)
    (h : ⊤ ≤ u.left ⁻¹ᵁ U) : ⊤ ≤ x.left ⁻¹ᵁ (A.borel.torsor.proj.left ⁻¹ᵁ preimageOpen A U) := by
  subst hu
  exact h

/-- The value of a function pulled back from `F`. -/
theorem pointValue_pullFixed {y : affineBase B ⟶ F.tot} (hy : x ≫ A.toFixed = y)
    (e' : ⊤ ≤ y.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U)) (f : totalSections C.hom F.proj.left U) :
    A.borel.torsor.pointValue x e (pullFixed A U f) = F.pointValue y e' f :=
  SchemeTorsor.specPullback_overMap_eq_pointValue (congrArg CommaMorphism.left hy) e' f

/-- The value of a scalar. -/
theorem pointValue_scalarFunctions (φ : A.borel.algebra ⟶ B)
    (h : x ≫ A.borel.torsor.proj ≫ snd C _ = affineMap φ) (r : A.borel.algebra) :
    A.borel.torsor.pointValue x e (scalarFunctions A U r) = φ.hom r := by
  have h' : x.left ≫ (A.borel.torsor.proj ≫ snd C _).left =
      Spec.map (CommRingCat.ofHom φ.hom.toRingHom) := congrArg CommaMorphism.left h
  have h₁ := BunG.specPullback_overMap (g := x.left)
    (hg := (congrArg (x.left ≫ ·) (Over.w A.borel.torsor.proj)).trans (Over.w x)) (e := e)
    (h := (A.borel.torsor.proj ≫ snd C _).left)
    (hh := (Over.w _).trans (Over.w A.borel.torsor.proj).symm) (eh := le_top)
    (toSpecSections A.borel.algebra r)
  exact Eq.trans (by rfl) (h₁.trans (BunG.specPullback_toSpecSections φ.hom h' r))

end Value

variable {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts X C F R₀ R₁ R a₀ a₁) {ξ a : H ⧸ P.borel} {α : X} {W : C.left.Modules}
  {i : F.associatedBundle (FDComod.character k α) ⟶ W}
  {π : W ⟶ Scheme.Modules.structureModule C.left} {h : i ≫ π = 0}
  (hs : (ShortComplex.mk i π h).ShortExact)

include hs in
/-- **The multiple of a point in terms of its transition**: for a function `γ` on the overlap, which
is a difference of functions on the charts only if the extension splits, `r γ + a (b)` is such a
difference for the multiple `r` and the transition `b` of a point. -/
theorem exists_transition_coordinate :
    ∃ γ : R, (∀ o₀ o₁, γ = a₀ o₀ - c.point (Multiplicative.ofAdd α) * a₁ o₁ →
        ∃ s : Scheme.Modules.structureModule C.left ⟶ W, s ≫ π = 𝟙 _) ∧
      ∀ (A : BunUnipotentPoint P C F) (r : A.borel.algebra), IsExtensionMultiple A ξ a i π r →
      ∀ (e₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot)
        (e₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot)
        (b : H ⧸ P.borel →ₐ[k] (chartFunctor R).obj A.borel.algebra),
        e₀ ≫ A.toFixed = (c.frame A.borel.algebra).sect₀ →
        e₀ ≫ A.borel.torsor.proj = (c.frame A.borel.algebra).incl₀ →
        e₁ ≫ A.borel.torsor.proj = (c.frame A.borel.algebra).incl₁ →
        (c.frame A.borel.algebra).res₁ ≫ e₁ =
          lift ((c.frame A.borel.algebra).res₀ ≫ e₀) (algHomEquivSpec b) ≫ A.borel.torsor.act →
        ∃ q₀ q₁, γ ⊗ₜ r + b a = (chartMap a₀).app A.borel.algebra q₀ -
          b ξ * (chartMap a₁).app A.borel.algebra q₁ := by
  have := c.isOpenPair.left
  have := c.isOpenPair.right
  have : IsAffine (affineBase R₀).left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine (affineBase R₁).left := inferInstanceAs (IsAffine (Spec _))
  let U₀ := c.chart₀.left.opensRange
  let U₁ := c.chart₁.left.opensRange
  have hU₀ : IsAffineOpen U₀ := isAffineOpen_opensRange _
  have hU₁ : IsAffineOpen U₁ := isAffineOpen_opensRange _
  have := SchemeTorsor.isQuasicoherent_associatedBundle F (FDComod.character k α)
  have hlift {U : C.left.Opens} (hU : IsAffineOpen U) : ∃ w : Γ(W, U), π.app U w =
      (show Γ(Scheme.Modules.structureModule C.left, U) from (1 : Γ(C.left, U))) :=
    Scheme.Modules.app_surjective_of_openCohomology_eq_zero hs
      (Scheme.Modules.isAcyclicOn_of_isAffineOpen hU 0) _
  obtain ⟨w₀, hw₀⟩ := hlift hU₀
  obtain ⟨w₁, hw₁⟩ := hlift hU₁
  let V := U₀ ⊓ U₁
  let v₀ := Scheme.Modules.sectionRes W (inf_le_left : V ≤ U₀) w₀
  let v₁ := Scheme.Modules.sectionRes W (inf_le_right : V ≤ U₁) w₁
  have hone {U : C.left.Opens} (hU : V ≤ U) : Scheme.Modules.sectionRes
      (Scheme.Modules.structureModule C.left) hU (show Γ(Scheme.Modules.structureModule C.left, U)
        from (1 : Γ(C.left, U))) = (show Γ(Scheme.Modules.structureModule C.left, V) from
          (1 : Γ(C.left, V))) := map_one (C.left.presheaf.map (homOfLE hU).op).hom
  have hv₀ : π.app V v₀ = (show Γ(Scheme.Modules.structureModule C.left, V) from
      (1 : Γ(C.left, V))) :=
    (Scheme.Modules.app_sectionRes π inf_le_left w₀).trans ((congrArg _ hw₀).trans (hone _))
  have hv₁ : π.app V v₁ = (show Γ(Scheme.Modules.structureModule C.left, V) from
      (1 : Γ(C.left, V))) :=
    (Scheme.Modules.app_sectionRes π inf_le_right w₁).trans ((congrArg _ hw₁).trans (hone _))
  obtain ⟨η, hη'⟩ : ∃ η, v₀ = v₁ + i.app V η := by
    have := hs.mono_f
    obtain ⟨η, hη⟩ := Scheme.Modules.exists_app_eq_of_exact hs.exact V (v₀ - v₁)
      ((map_sub (π.app V).hom v₀ v₁).trans (by rw [hv₀, hv₁, sub_self]))
    exact ⟨η, eq_add_of_sub_eq' hη.symm⟩
  let t : affineBase R ⟶ F.tot := affineMap a₀ ≫ c.sect₀
  have hw : affineMap a₀ ≫ c.chart₀ = affineMap a₁ ≫ c.chart₁ := c.isPullback.w
  have ht : ⊤ ≤ t.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ V) := by
    have h₁ : t ≫ F.proj = affineMap a₀ ≫ c.chart₀ := by
      rw [Category.assoc, c.sect₀_proj]
    intro p _
    have e : F.proj.left (t.left p) = c.chart₀.left ((affineMap a₀).left p) :=
      congrArg (fun z ↦ z.left p) h₁
    exact ⟨⟨_, e.symm⟩, ⟨_, (e.trans (congrArg (fun z ↦ z.left p) hw)).symm⟩⟩
  refine ⟨F.pointValue t ht (lineFunction η), fun o₀ o₁ ho ↦ ?_,
    fun A r hr e₀ e₁ b he₀ hp₀ hp₁ hb ↦ ?_⟩
  · have hi₀ : ⊤ ≤ c.chart₀.left ⁻¹ᵁ U₀ := fun p _ ↦ ⟨_, rfl⟩
    have hi₁ : ⊤ ≤ c.chart₁.left ⁻¹ᵁ U₁ := fun p _ ↦ ⟨_, rfl⟩
    obtain ⟨s₀, hs₀⟩ := (bijective_pointValue_lineFunction c.sect₀_proj hi₀ le_rfl α).2 o₀
    obtain ⟨s₁, hs₁⟩ := (bijective_pointValue_lineFunction c.sect₁_proj hi₁ le_rfl α).2 o₁
    let t₁ : affineBase R ⟶ F.tot := affineMap a₁ ≫ c.sect₁
    have ht₁ : t₁ ≫ F.proj = affineMap a₀ ≫ c.chart₀ := by
      rw [Category.assoc, c.sect₁_proj, hw]
    have hp := c.isPullback.map (Over.forget _)
    have : IsOpenImmersion (affineMap a₀).left :=
      MorphismProperty.of_isPullback hp.flip ‹IsOpenImmersion c.chart₁.left›
    have : IsOpenImmersion (affineMap a₀ ≫ c.chart₀).left :=
      inferInstanceAs (IsOpenImmersion ((affineMap a₀).left ≫ c.chart₀.left))
    have hV : ⊤ ≤ (affineMap a₀ ≫ c.chart₀).left ⁻¹ᵁ V := fun p _ ↦
      ⟨⟨_, rfl⟩, ⟨_, (congrArg (fun z ↦ z.left p) hw).symm⟩⟩
    have hV' : V ≤ (affineMap a₀ ≫ c.chart₀).left.opensRange := by
      rintro _ ⟨⟨x₀, rfl⟩, x₁, hx⟩
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x₀ x₁ hx.symm
      refine ⟨hp.isoPullback.inv z, ?_⟩
      have := congrArg (fun f ↦ f z) hp.isoPullback_inv_fst
      exact congrArg c.chart₀.left (this.trans hz)
    have hη : Scheme.Modules.sectionRes _ (inf_le_left : V ≤ U₀) s₀ -
        Scheme.Modules.sectionRes _ (inf_le_right : V ≤ U₁) s₁ = η := by
      refine (bijective_pointValue_lineFunction (by rw [Category.assoc, c.sect₀_proj])
        hV hV' α).1 (Eq.trans ?_ ho.symm)
      have k₀ : ⊤ ≤ c.sect₀.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₀) := le_preimage_proj c.sect₀_proj hi₀
      have k₁ : ⊤ ≤ c.sect₁.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₁) := le_preimage_proj c.sect₁_proj hi₁
      have l₀ : ⊤ ≤ t.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₀) := fun p hp ↦ (ht hp).1
      have l₁ : ⊤ ≤ t.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₁) := fun p hp ↦ (ht hp).2
      have l₁' : ⊤ ≤ t₁.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₁) := fun p _ ↦ k₁ trivial
      show F.pointValue t ht (lineFunction _) = _
      rw [lineFunction_sub, map_sub, lineFunction_res, lineFunction_res,
        SchemeTorsor.pointValue_totalRes _ ht l₀, SchemeTorsor.pointValue_totalRes _ ht l₁,
        pointValue_lineFunction_act s₁ l₁ c.point c.transition.symm l₁',
        SchemeTorsor.pointValue_affineMap k₀ a₀ rfl l₀,
        SchemeTorsor.pointValue_affineMap k₁ a₁ rfl l₁']
      exact congrArg₂ (fun x y ↦ a₀.hom x - c.point (Multiplicative.ofAdd α) * a₁.hom y) hs₀ hs₁
    have hz {U : C.left.Opens} (s : Γ(F.associatedBundle (FDComod.character k α), U)) :
        π.app U (i.app U s) = 0 := congrArg (fun f ↦ Scheme.Modules.Hom.app f U s) h
    refine Scheme.Modules.exists_section_of_lifts (top_le_iff.1 fun p _ ↦ ?_) (w₀ - i.app U₀ s₀)
      (w₁ - i.app U₁ s₁) ?_ ?_ ?_
    · exact (c.isOpenPair.covers p).imp id id
    · rw [map_sub, hz, sub_zero, hw₀]
    · rw [map_sub, hz, sub_zero, hw₁]
    · rw [map_sub, map_sub, ← Scheme.Modules.app_sectionRes, ← Scheme.Modules.app_sectionRes]
      have e := congrArg (i.app V) hη
      rw [map_sub] at e
      exact sub_eq_sub_iff_sub_eq_sub.2 ((sub_eq_of_eq_add' hη').trans e.symm)
  obtain ⟨f, hf, hf', hres⟩ := hr
  let E := A.borel.torsor
  let K := A.borel.algebra
  let y₀ : affineBase ((chartFunctor R).obj K) ⟶ E.tot := (c.frame K).res₀ ≫ e₀
  let y₁ : affineBase ((chartFunctor R).obj K) ⟶ E.tot := (c.frame K).res₁ ≫ e₁
  have hu₀ : e₀ ≫ E.proj ≫ fst C _ = affineMap (chartLeft R₀ K) ≫ c.chart₀ := by
    rw [← Category.assoc, hp₀]
    exact chartIncl_fst c.chart₀ K
  have hu₁ : e₁ ≫ E.proj ≫ fst C _ = affineMap (chartLeft R₁ K) ≫ c.chart₁ := by
    rw [← Category.assoc, hp₁]
    exact chartIncl_fst c.chart₁ K
  have hy₀ : y₀ ≫ E.proj = chartIncl (affineMap a₀ ≫ c.chart₀) K := by
    rw [Category.assoc, hp₀]
    exact chartMap_chartIncl a₀ c.chart₀ K
  have hy : y₀ ≫ E.proj ≫ fst C _ = affineMap (chartLeft R K) ≫ affineMap a₀ ≫ c.chart₀ := by
    rw [← Category.assoc, hy₀]
    exact chartIncl_fst _ K
  have k₀ : ⊤ ≤ e₀.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ preimageOpen A U₀) :=
    le_preimageOpen A hu₀ fun p _ ↦ ⟨_, rfl⟩
  have k₁ : ⊤ ≤ e₁.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ preimageOpen A U₁) :=
    le_preimageOpen A hu₁ fun p _ ↦ ⟨_, rfl⟩
  have l₀ : ⊤ ≤ y₀.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ preimageOpen A U₀) :=
    le_preimageOpen A hy fun p _ ↦ ⟨_, rfl⟩
  have l₁ : ⊤ ≤ y₀.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ preimageOpen A U₁) :=
    le_preimageOpen A (hy.trans (congrArg (_ ≫ ·) hw)) fun p _ ↦ ⟨_, rfl⟩
  have m₀ : ⊤ ≤ y₀.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ preimageOpen A V) := le_inf l₀ l₁
  have m₁ : ⊤ ≤ y₁.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ preimageOpen A U₁) := fun p _ ↦ k₁ trivial
  have key := hf' V ⟨v₁, hv₁⟩ ⟨v₀, hv₀⟩ η hη'
  rw [hres U₀ V inf_le_left ⟨w₀, hw₀⟩ ⟨v₀, hv₀⟩ rfl,
    hres U₁ V inf_le_right ⟨w₁, hw₁⟩ ⟨v₁, hv₁⟩ rfl] at key
  have hF : y₀ ≫ A.toFixed = affineMap (chartLeft R K) ≫ t := by
    rw [Category.assoc, he₀]
    exact (affineMap_comp_assoc _ _ c.sect₀).symm.trans
      ((congrArg (affineMap · ≫ c.sect₀) (chartLeft_chartMap a₀ K)).trans
        (affineMap_comp_assoc _ _ c.sect₀))
  have hS : y₀ ≫ E.proj ≫ snd C _ = affineMap (chartRight R K) := by
    rw [← Category.assoc, hy₀]
    exact chartIncl_snd _ K
  have key' := congrArg (E.pointValue y₀ m₀) key
  rw [map_add, map_mul, SchemeTorsor.pointValue_totalRes (preimageOpen_mono A inf_le_left) m₀ l₀,
    SchemeTorsor.pointValue_totalRes (preimageOpen_mono A inf_le_right) m₀ l₁,
    pointValue_scalarFunctions A m₀ _ hS, pointValue_pullFixed A m₀ hF (fun p _ ↦ ht trivial),
    ← SchemeTorsor.IsCrossed.pointValue_act (hf U₁ ⟨w₁, hw₁⟩) y₀ b l₁ hb.symm m₁] at key'
  refine ⟨E.pointValue e₀ k₀ (f U₀ ⟨w₀, hw₀⟩), E.pointValue e₁ k₁ (f U₁ ⟨w₁, hw₁⟩), ?_⟩
  have h₂ := SchemeTorsor.pointValue_affineMap ht (chartLeft R K) rfl (fun p _ ↦ ht trivial)
    (lineFunction η)
  have h₃ := SchemeTorsor.pointValue_affineMap k₀ ((chartMap a₀).app K) rfl l₀ (f U₀ ⟨w₀, hw₀⟩)
  have h₄ := SchemeTorsor.pointValue_affineMap k₁ ((chartMap a₁).app K) rfl m₁ (f U₁ ⟨w₁, hw₁⟩)
  rw [h₂] at key'
  have h₅ := (h₃.symm.trans key').trans (congrArg (· * b ξ + b a + _) h₄)
  have h₆ : F.pointValue t ht (lineFunction η) ⊗ₜ[k] r = (chartRight R K).hom r *
      (chartLeft R K).hom (F.pointValue t ht (lineFunction η)) := by
    simp
  rw [h₆]
  linear_combination -h₅

end LanglandsStatement
