import Canon.Lemmas.SatakeTheory.Tori.Mates.ActionOnArrows
import Canon.Lemmas.CategoryTheory.FiberedCategory.PullbackFunctor

/-!
# Actions given by spans keep couniversal arrows

A functor `S` between categories over operators has **couniversal** arrows `S N ⟶ N'`: every
`S K ⟶ N'` over an identity comes from exactly one arrow `K ⟶ N`.  Where a word of colours keeps the
couniversal arrows of the pullbacks to modules with labels, the action of a colour given by spans
keeps those of the categories themselves.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsCouniversalOver`
* `SatakeTheory.MainEquivalence.isCouniversalOver_iff`: couniversal arrows of a pullback.
* `SatakeTheory.MainEquivalence.IsCouniversalOver.of_spans`
-/

open CategoryTheory Functor SegalAction

namespace SatakeTheory.MainEquivalence

/-- An arrow `S N ⟶ N'` is **couniversal** among the objects over `s`. -/
def IsCouniversalOver {𝒮 𝒴 𝒵 : Type*} [Category* 𝒮] [Category* 𝒴] [Category* 𝒵] (P : 𝒴 ⥤ 𝒮)
    (P' : 𝒵 ⥤ 𝒮) (S : 𝒴 ⥤ 𝒵) (s : 𝒮) {N : 𝒴} {N' : 𝒵} (ν : S.obj N ⟶ N') : Prop :=
  ∀ ⦃K : 𝒴⦄ (_ : P.obj K = s) ⦃g : S.obj K ⟶ N'⦄ (_ : P'.IsHomLift (𝟙 s) g),
    ∃! f : K ⟶ N, P.IsHomLift (𝟙 s) f ∧ S.map f ≫ ν = g

section

variable {𝒟 𝒮 𝒳 𝒩 𝒴 𝒵 : Type*} [Category* 𝒟] [Category* 𝒮] [Category* 𝒳] [Category* 𝒩]
  [Category* 𝒴] [Category* 𝒵] {κ : 𝒟 ⥤ 𝒮} {p : 𝒳 ⥤ 𝒟} {p' : 𝒩 ⥤ 𝒟} {P : 𝒴 ⥤ 𝒮} {P' : 𝒵 ⥤ 𝒮}
  {F : 𝒳 ⥤ 𝒩} {S : 𝒴 ⥤ 𝒵} {B : 𝒳 ⥤ 𝒴} {B' : 𝒩 ⥤ 𝒵} (h : IsPullbackFunctor B p κ P)
  (h' : IsPullbackFunctor B' p' κ P') (e : F ⋙ B' ≅ B ⋙ S)

include h h' in
/-- Couniversal arrows of a pullback. -/
theorem isCouniversalOver_iff {o : 𝒟}
    (hF : ∀ {x y : 𝒳} {f : x ⟶ y}, p.IsHomLift (𝟙 o) f → p'.IsHomLift (𝟙 o) (F.map f))
    (he : ∀ {x : 𝒳}, p.obj x = o → P'.IsHomLift (𝟙 (κ.obj o)) (e.hom.app x)) {N : 𝒳} {N' : 𝒩}
    {ν : F.obj N ⟶ N'} (hN : p.obj N = o) (hν : p'.IsHomLift (𝟙 o) ν)
    {μ : S.obj (B.obj N) ⟶ B'.obj N'} (hμ : B'.map ν = e.hom.app N ≫ μ) :
    IsCouniversalOver p p' F o ν ↔ IsCouniversalOver P P' S (κ.obj o) μ := by
  have comp {K : 𝒳} (d : K ⟶ N) : B'.map (F.map d ≫ ν) = e.hom.app K ≫ S.map (B.map d) ≫ μ := by
    rw [B'.map_comp, hμ, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ μ) (e.hom.naturality d)
  have lift {K : 𝒳} {d : K ⟶ N} (hd : p.IsHomLift (𝟙 o) d) : P.IsHomLift (𝟙 (κ.obj o)) (B.map d) :=
    κ.map_id o ▸ h.isHomLift_map (𝟙 o) d hd
  have lift' {K : 𝒳} {d : K ⟶ N} (hd : p.IsHomLift (𝟙 o) d) : p'.IsHomLift (𝟙 o) (F.map d ≫ ν) := by
    have := hF hd
    have h₂ : p'.IsHomLift (𝟙 o ≫ 𝟙 o) (F.map d ≫ ν) := inferInstance
    rwa [Category.comp_id] at h₂
  constructor
  · intro H K hK g hg
    obtain ⟨K, hK', rfl⟩ := h.exists_obj o K hK
    have h₁ := he hK'
    have h₂ : P'.IsHomLift (𝟙 (κ.obj o) ≫ 𝟙 (κ.obj o)) (e.hom.app K ≫ g) := inferInstance
    rw [Category.comp_id, ← κ.map_id] at h₂
    have h₃ := hF (IsHomLift.id hK')
    obtain ⟨g', ⟨hg', hg₁⟩, -⟩ := h'.existsUnique_hom (𝟙 o) (IsHomLift.domain_eq p' (𝟙 o)
      (F.map (𝟙 K))) (IsHomLift.codomain_eq p' (𝟙 o) ν) _ h₂
    obtain ⟨d, ⟨hd, hd'⟩, hu⟩ := H hK' hg'
    refine ⟨B.map d, ⟨lift hd, ?_⟩, fun f ⟨hf, hf'⟩ => ?_⟩
    · rw [← cancel_epi (e.hom.app K), ← comp, hd', hg₁]
    · rw [← κ.map_id] at hf
      obtain ⟨d', ⟨hd₁, rfl⟩, -⟩ := h.existsUnique_hom (𝟙 o) hK' hN f hf
      rw [hu d' ⟨hd₁, h'.hom_ext (𝟙 o) (lift' hd₁) hg' (by rw [comp, hf', hg₁])⟩]
  · intro H K hK g hg
    have h₁ := he hK
    have h₂ : P'.IsHomLift (𝟙 (κ.obj o)) (B'.map g) := κ.map_id o ▸ h'.isHomLift_map (𝟙 o) g hg
    have h₃ : P'.IsHomLift (𝟙 (κ.obj o) ≫ 𝟙 (κ.obj o)) (inv (e.hom.app K) ≫ B'.map g) :=
      inferInstance
    rw [Category.comp_id] at h₃
    obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := H (K := B.obj K) (by
      have := h.isHomLift_map (𝟙 o) (𝟙 K) (IsHomLift.id hK)
      exact IsHomLift.domain_eq P (κ.map (𝟙 o)) (B.map (𝟙 K))) h₃
    rw [← κ.map_id] at hf
    obtain ⟨d, ⟨hd, rfl⟩, -⟩ := h.existsUnique_hom (𝟙 o) hK hN f hf
    refine ⟨d, ⟨hd, h'.hom_ext (𝟙 o) (lift' hd) hg (by rw [comp, hf', IsIso.hom_inv_id_assoc])⟩,
      fun d' ⟨hd', h₄⟩ => h.hom_ext (𝟙 o) hd' hd (hu _ ⟨lift hd', ?_⟩)⟩
    rw [← cancel_epi (e.hom.app K), ← comp, h₄, IsIso.hom_inv_id_assoc]

end

section

variable {𝒟 𝒜 𝒳 𝒩 : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  (F : LinearHom q r r') (hr : IsTensored q r o T) (hr' : IsTensored q r' o T) (W : Word q o T)

/-- A word that keeps couniversal arrows keeps them also in the form of spans. -/
theorem bijective_of_spans {x : 𝒳} {x' : 𝒩} {m y : (r ⋙ q).Fiber o} {n z : (r' ⋙ q).Fiber o}
    {g : r.obj x ≅ W.obj} (hg : q.IsHomLift (𝟙 (q.obj W.obj)) g.hom)
    {π : x ⟶ Fiber.fiberInclusion.obj m} (hπ₁ : (r ⋙ q).IsStronglyCocartesian W.t π)
    {c : x ⟶ Fiber.fiberInclusion.obj y} (hc₁ : (r ⋙ q).IsStronglyCocartesian W.s c)
    {π' : x' ⟶ Fiber.fiberInclusion.obj n} (hπ₂ : (r' ⋙ q).IsStronglyCocartesian W.t π')
    {c' : x' ⟶ Fiber.fiberInclusion.obj z} (hc₂ : (r' ⋙ q).IsStronglyCocartesian W.s c')
    {v : F.toFunctor.obj x ⟶ x'} (hv : (r' ⋙ q).IsHomLift (𝟙 (q.obj W.obj)) v)
    (hv' : IsIso (r'.map v)) {ε : F.fibreFunctor.obj m ⟶ n} {θ : F.fibreFunctor.obj y ⟶ z}
    (hπ : F.toFunctor.map π ≫ Fiber.fiberInclusion.map ε = v ≫ π')
    (hc : F.toFunctor.map c ≫ Fiber.fiberInclusion.map θ = v ≫ c')
    (hW : ∀ Z, Function.Bijective fun d : Z ⟶ hr.valueFiber W m =>
      F.fibreFunctor.map d ≫ actHom F hr hr' W ε) (Z : (r ⋙ q).Fiber o) :
    Function.Bijective fun d : Z ⟶ y => F.fibreFunctor.map d ≫ θ := by
  have h₁ : q.IsHomLift (𝟙 (q.obj W.obj)) (F.overIso.hom.app x) :=
    F.isHomLift_app x (IsHomLift.domain_eq (r ⋙ q) W.t π)
  have h₂ : q.IsHomLift (𝟙 (q.obj W.obj)) (r'.map v) := SegalAction.isHomLift_map _ _
  let g' : r'.obj x' ≅ W.obj := (asIso (r'.map v)).symm ≪≫ F.overIso.app x ≪≫ g
  have h₃ : q.IsHomLift (𝟙 (q.obj W.obj)) g'.hom := by
    have : q.IsHomLift (𝟙 (q.obj W.obj)) (F.overIso.app x).hom := h₁
    have h : q.IsHomLift (𝟙 (q.obj W.obj) ≫ 𝟙 _ ≫ 𝟙 _)
      (inv (r'.map v) ≫ (F.overIso.app x).hom ≫ g.hom) := inferInstance
    rwa [Category.comp_id, Category.comp_id] at h
  obtain ⟨β, β', h⟩ := F.exists_iso_of_spans_hom hr W hr' g g' π c π' c' v (by simp [g']) ε θ hπ hc
  refine (congrArg Function.Bijective (funext fun d => ?_)).mp
    (β'.symm.homToEquiv.bijective.comp ((hW Z).comp (β.homToEquiv (Z := Z)).bijective))
  change (F.fibreFunctor.map (d ≫ β.hom) ≫ actHom F hr hr' W ε) ≫ β'.inv = F.fibreFunctor.map d ≫ θ
  rw [Iso.comp_inv_eq, Category.assoc, h, Functor.map_comp, Category.assoc]
  rfl

/-- Couniversal arrows between fibres. -/
theorem isCouniversalOver_fiber_iff {m : (r ⋙ q).Fiber o} {n : (r' ⋙ q).Fiber o}
    {ε : F.fibreFunctor.obj m ⟶ n} :
    IsCouniversalOver (r ⋙ q) (r' ⋙ q) F.toFunctor o (N := Fiber.fiberInclusion.obj m)
      (Fiber.fiberInclusion.map ε) ↔
        ∀ Z, Function.Bijective fun d : Z ⟶ m => F.fibreFunctor.map d ≫ ε := by
  refine ⟨fun h Z => ⟨fun d d' hd => ?_, fun g => ?_⟩, fun h K hK g hg => ?_⟩
  · exact Fiber.hom_ext ((h Z.2 (F.fibreFunctor.map d ≫ ε).2).unique ⟨d.2, rfl⟩
      ⟨d'.2, (congrArg Fiber.fiberInclusion.map hd).symm⟩)
  · obtain ⟨f, ⟨hf, hf'⟩, -⟩ := h Z.2 g.2
    exact ⟨⟨f, hf⟩, Fiber.hom_ext hf'⟩
  · obtain ⟨d, hd⟩ := (h (Fiber.mk hK)).2 (⟨g, hg⟩ : F.fibreFunctor.obj (Fiber.mk hK) ⟶ n)
    refine ⟨Fiber.fiberInclusion.map d, ⟨d.2, congrArg Fiber.fiberInclusion.map hd⟩,
      fun f ⟨hf, hf'⟩ => ?_⟩
    have h' : F.fibreFunctor.map (⟨f, hf⟩ : Fiber.mk hK ⟶ m) ≫ ε = ⟨g, hg⟩ := Fiber.hom_ext hf'
    exact congrArg Fiber.fiberInclusion.map ((h (Fiber.mk hK)).1 (h'.trans hd.symm))

end

section

variable {𝒟 𝒜 E 𝒮 : Type*} [Category* 𝒟] [Category* 𝒜] [Category* E] [Category* 𝒮] {Φ : 𝒜 ⥤ E}
  {q : 𝒜 ⥤ 𝒟} {κ : 𝒟 ⥤ 𝒮} {P : E ⥤ 𝒮}

/-- Isomorphisms over an identity come from isomorphisms. -/
theorem exists_iso_of_isPullbackFunctor (h : IsPullbackFunctor Φ q κ P) {a b : 𝒜} {R : 𝒟}
    (ha : q.obj a = R) (hb : q.obj b = R) (i : Φ.obj a ≅ Φ.obj b)
    (hi : P.IsHomLift (𝟙 (κ.obj R)) i.hom) :
    ∃ j : a ≅ b, q.IsHomLift (𝟙 R) j.hom ∧ Φ.map j.hom = i.hom := by
  have hi' : P.IsHomLift (𝟙 (κ.obj R)) i.inv := inferInstance
  rw [← κ.map_id] at hi hi'
  obtain ⟨f, ⟨hf, hf'⟩, -⟩ := h.existsUnique_hom (𝟙 R) ha hb i.hom hi
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := h.existsUnique_hom (𝟙 R) hb ha i.inv hi'
  have h₁ : q.IsHomLift (𝟙 R ≫ 𝟙 R) (f ≫ g) := inferInstance
  have h₂ : q.IsHomLift (𝟙 R ≫ 𝟙 R) (g ≫ f) := inferInstance
  rw [Category.comp_id] at h₁ h₂
  exact ⟨⟨f, g, h.hom_ext (𝟙 R) h₁ (IsHomLift.id ha) (by simp [hf', hg']),
    h.hom_ext (𝟙 R) h₂ (IsHomLift.id hb) (by simp [hf', hg'])⟩, hf, hf'⟩

/-- An arrow over an identity is an isomorphism if its image is. -/
theorem isIso_of_isPullbackFunctor (h : IsPullbackFunctor Φ q κ P) {a b : 𝒜} {R : 𝒟} {f : a ⟶ b}
    (hf : q.IsHomLift (𝟙 R) f) (hf' : IsIso (Φ.map f)) : IsIso f := by
  have h' := h.isHomLift_map (𝟙 R) f hf
  rw [κ.map_id] at h'
  obtain ⟨j, hj, hj'⟩ := exists_iso_of_isPullbackFunctor h (IsHomLift.domain_eq q (𝟙 R) f)
    (IsHomLift.codomain_eq q (𝟙 R) f) (asIso (Φ.map f)) h'
  rw [h.hom_ext (𝟙 R) hf hj hj'.symm]
  infer_instance

end

section

variable {𝒟 𝒜 𝒳 𝒩 𝒮 ℱ 𝒞 𝒴 𝒵 : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* 𝒩]
  [Category* 𝒮] [Category* ℱ] [Category* 𝒞] [Category* 𝒴] [Category* 𝒵]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  {F : LinearHom q r r'} {hr : IsTensored q r o T} {hr' : IsTensored q r' o T} {W : Word q o T}
  {κ : 𝒟 ⥤ 𝒮} {ζ : 𝒟 ⥤ ℱ} {P : 𝒞 ⥤ ℱ} {P₁ : 𝒴 ⥤ 𝒮} {P₂ : 𝒵 ⥤ 𝒮} {c₁ : 𝒴 ⥤ 𝒞} {c₂ : 𝒵 ⥤ 𝒞}
  {S : 𝒴 ⥤ 𝒵} {A : 𝒜 ⥤ 𝒞} {B₁ : 𝒳 ⥤ 𝒴} {B₂ : 𝒩 ⥤ 𝒵} (hA : IsPullbackFunctor A q ζ P)
  (h₁ : IsPullbackFunctor B₁ (r ⋙ q) κ P₁) (h₂ : IsPullbackFunctor B₂ (r' ⋙ q) κ P₂)
  (e₁ : r ⋙ A = B₁ ⋙ c₁) (e₂ : r' ⋙ A = B₂ ⋙ c₂) (e : F.toFunctor ⋙ B₂ = B₁ ⋙ S)

include hA h₁ h₂ e₁ e₂ e

/-- **Words that keep couniversal arrows** keep them also in the form of spans. -/
theorem IsCouniversalOver.of_spans
    (hW : ∀ {m n} {ε : F.fibreFunctor.obj m ⟶ n},
      (∀ Z, Function.Bijective fun d : Z ⟶ m => F.fibreFunctor.map d ≫ ε) →
        ∀ Z, Function.Bijective fun d : Z ⟶ hr.valueFiber W m =>
          F.fibreFunctor.map d ≫ actHom F hr hr' W ε) {N M x : 𝒴} {N' M' x' : 𝒵}
    (γ : c₁.obj x ≅ A.obj W.obj) (hγ : P.IsHomLift (𝟙 (ζ.obj (q.obj W.obj))) γ.hom)
    {π : x ⟶ N} (hπ : P₁.IsStronglyCocartesian (κ.map W.t) π)
    {a : x ⟶ M} (ha : P₁.IsStronglyCocartesian (κ.map W.s) a)
    {π' : x' ⟶ N'} (hπ' : P₂.IsStronglyCocartesian (κ.map W.t) π')
    {a' : x' ⟶ M'} (ha' : P₂.IsStronglyCocartesian (κ.map W.s) a')
    {u : S.obj x ⟶ x'} (hu : P₂.IsHomLift (𝟙 (κ.obj (q.obj W.obj))) u) (hu' : IsIso (c₂.map u))
    {ν : S.obj N ⟶ N'} (hν : P₂.IsHomLift (𝟙 (κ.obj o)) ν)
    {θ : S.obj M ⟶ M'} (hθ : P₂.IsHomLift (𝟙 (κ.obj o)) θ)
    (h : S.map π ≫ ν = u ≫ π') (h' : S.map a ≫ θ = u ≫ a')
    (hc : IsCouniversalOver P₁ P₂ S (κ.obj o) ν) : IsCouniversalOver P₁ P₂ S (κ.obj o) θ := by
  obtain ⟨N, hN, rfl⟩ := h₁.exists_obj o N (IsHomLift.codomain_eq P₁ (κ.map W.t) π)
  obtain ⟨M, hM, rfl⟩ := h₁.exists_obj o M (IsHomLift.codomain_eq P₁ (κ.map W.s) a)
  obtain ⟨x, hx, rfl⟩ := h₁.exists_obj _ x (IsHomLift.domain_eq P₁ (κ.map W.s) a)
  obtain ⟨N', hN', rfl⟩ := h₂.exists_obj o N' (IsHomLift.codomain_eq P₂ (κ.map W.t) π')
  obtain ⟨M', hM', rfl⟩ := h₂.exists_obj o M' (IsHomLift.codomain_eq P₂ (κ.map W.s) a')
  obtain ⟨x', hx', rfl⟩ := h₂.exists_obj _ x' (IsHomLift.domain_eq P₂ (κ.map W.s) a')
  let E : F.toFunctor ⋙ B₂ ≅ B₁ ⋙ S := eqToIso e
  have hF {y : 𝒳} {d : 𝒟} (hy : (r ⋙ q).obj y = d) : (r' ⋙ q).obj (F.toFunctor.obj y) = d :=
    F.obj_eq (Fiber.mk hy)
  have hE {y : 𝒳} {d : 𝒟} (hy : (r ⋙ q).obj y = d) :
      P₂.IsHomLift (𝟙 (κ.obj d)) (E.hom.app y) := by
    have h : P₂.IsHomLift (κ.map (𝟙 d)) (B₂.map (𝟙 (F.toFunctor.obj y))) :=
      h₂.isHomLift_map (𝟙 d) (𝟙 _) (IsHomLift.id (hF hy))
    rw [eqToIso.hom, eqToHom_app]
    exact IsHomLift.eqToHom_domain_lift_id _ (IsHomLift.domain_eq P₂ (κ.map (𝟙 d))
      (B₂.map (𝟙 (F.toFunctor.obj y))))
  -- lifts of arrows to the operators with labels
  have lift₁ {y z : 𝒳} {d d' : 𝒟} (hy : (r ⋙ q).obj y = d) (hz : (r ⋙ q).obj z = d') (f : d ⟶ d')
      {ψ : B₁.obj y ⟶ B₁.obj z} (hψ : P₁.IsStronglyCocartesian (κ.map f) ψ) :
      ∃ φ : y ⟶ z, (r ⋙ q).IsStronglyCocartesian f φ ∧ B₁.map φ = ψ := by
    obtain ⟨φ, ⟨hφ, rfl⟩, -⟩ := h₁.existsUnique_hom f hy hz ψ hψ.toIsHomLift
    exact ⟨φ, h₁.isStronglyCocartesian f φ hφ hψ, rfl⟩
  have lift₂ {y z : 𝒩} {d d' : 𝒟} (hy : (r' ⋙ q).obj y = d) (hz : (r' ⋙ q).obj z = d') (f : d ⟶ d')
      {ψ : B₂.obj y ⟶ B₂.obj z} (hψ : P₂.IsStronglyCocartesian (κ.map f) ψ) :
      ∃ φ : y ⟶ z, (r' ⋙ q).IsStronglyCocartesian f φ ∧ B₂.map φ = ψ := by
    obtain ⟨φ, ⟨hφ, rfl⟩, -⟩ := h₂.existsUnique_hom f hy hz ψ hψ.toIsHomLift
    exact ⟨φ, h₂.isStronglyCocartesian f φ hφ hψ, rfl⟩
  have lift {y : 𝒳} {z : 𝒩} {d : 𝒟} (hy : (r ⋙ q).obj y = d) (hz : (r' ⋙ q).obj z = d)
      {ψ : S.obj (B₁.obj y) ⟶ B₂.obj z} (hψ : P₂.IsHomLift (𝟙 (κ.obj d)) ψ) :
      ∃ φ : F.toFunctor.obj y ⟶ z, (r' ⋙ q).IsHomLift (𝟙 d) φ ∧ B₂.map φ = E.hom.app y ≫ ψ := by
    have h := hE hy
    have h' : P₂.IsHomLift (𝟙 (κ.obj d) ≫ 𝟙 (κ.obj d)) (E.hom.app y ≫ ψ) := inferInstance
    rw [Category.comp_id, ← κ.map_id] at h'
    obtain ⟨φ, hφ, -⟩ := h₂.existsUnique_hom (𝟙 d) (hF hy) hz _ h'
    exact ⟨φ, hφ⟩
  obtain ⟨π, hπ₁, rfl⟩ := lift₁ hx hN W.t hπ
  obtain ⟨a, ha₁, rfl⟩ := lift₁ hx hM W.s ha
  obtain ⟨π', hπ₂, rfl⟩ := lift₂ hx' hN' W.t hπ'
  obtain ⟨a', ha₂, rfl⟩ := lift₂ hx' hM' W.s ha'
  obtain ⟨u₁, hu₁, hu₂⟩ := lift hx hx' hu
  obtain ⟨ν₁, hν₁, hν₂⟩ := lift hN hN' hν
  obtain ⟨θ₁, hθ₁, hθ₂⟩ := lift hM hM' hθ
  have hg : P.IsHomLift (𝟙 (ζ.obj (q.obj W.obj))) (eqToIso (Functor.congr_obj e₁ x) ≪≫ γ).hom :=
    inferInstanceAs (P.IsHomLift (𝟙 (ζ.obj (q.obj W.obj)))
      (eqToHom (Functor.congr_obj e₁ x) ≫ γ.hom))
  obtain ⟨g, hg, -⟩ := exists_iso_of_isPullbackFunctor hA (a := r.obj x) hx rfl _ hg
  have hu₃ : IsIso (A.map (r'.map u₁)) := by
    have h := Functor.congr_hom e₂ u₁
    simp only [Functor.comp_map, hu₂, Functor.map_comp] at h
    rw [h]
    infer_instance
  have sq {y : 𝒳} {z : 𝒩} {v : x ⟶ y} {v' : x' ⟶ z} {d : 𝒟} {f : q.obj W.obj ⟶ d}
      (hv : (r ⋙ q).IsHomLift f v) (hv' : (r' ⋙ q).IsHomLift f v') {μ : S.obj (B₁.obj y) ⟶ B₂.obj z}
      {μ' : F.toFunctor.obj y ⟶ z} (hμ' : (r' ⋙ q).IsHomLift (𝟙 d) μ')
      (e : B₂.map μ' = E.hom.app y ≫ μ) (h : S.map (B₁.map v) ≫ μ = u ≫ B₂.map v') :
      F.toFunctor.map v ≫ μ' = u₁ ≫ v' := by
    have hv₁ := F.isHomLift_map f v
    have h₁ : (r' ⋙ q).IsHomLift (f ≫ 𝟙 _) (F.toFunctor.map v ≫ μ') := inferInstance
    have h₃ : (r' ⋙ q).IsHomLift (𝟙 _ ≫ f) (u₁ ≫ v') := inferInstance
    rw [Category.comp_id] at h₁
    rw [Category.id_comp] at h₃
    refine h₂.hom_ext f h₁ h₃ ?_
    have hE := E.hom.naturality v
    simp only [Functor.comp_map] at hE
    rw [Functor.map_comp, Functor.map_comp, e, hu₂, reassoc_of% hE, h, Category.assoc]
  have hF' {y z : 𝒳} {f : y ⟶ z} (_ : (r ⋙ q).IsHomLift (𝟙 o) f) :
      (r' ⋙ q).IsHomLift (𝟙 o) (F.toFunctor.map f) := F.isHomLift_map (𝟙 o) f
  rw [← isCouniversalOver_iff h₁ h₂ E hF' hE hN hν₁ hν₂] at hc
  rw [← isCouniversalOver_iff h₁ h₂ E hF' hE hM hθ₁ hθ₂]
  have hc' := (isCouniversalOver_fiber_iff F (m := Fiber.mk hN) (n := Fiber.mk hN')
    (ε := ⟨ν₁, hν₁⟩)).1 hc
  refine (isCouniversalOver_fiber_iff F (m := Fiber.mk hM) (n := Fiber.mk hM')
    (ε := ⟨θ₁, hθ₁⟩)).2 ?_
  exact bijective_of_spans F hr _ W (m := Fiber.mk hN) (y := Fiber.mk hM) (n := Fiber.mk hN')
    (z := Fiber.mk hM') (ε := ⟨ν₁, hν₁⟩) (θ := ⟨θ₁, hθ₁⟩) hg hπ₁ ha₁ hπ₂ ha₂ hu₁
      (isIso_of_isPullbackFunctor hA (SegalAction.isHomLift_map (𝟙 (q.obj W.obj)) u₁) hu₃)
        (sq hπ₁.toIsHomLift hπ₂.toIsHomLift hν₁ hν₂ h)
          (sq ha₁.toIsHomLift ha₂.toIsHomLift hθ₁ hθ₂ h') (hW hc')

end

end SatakeTheory.MainEquivalence
