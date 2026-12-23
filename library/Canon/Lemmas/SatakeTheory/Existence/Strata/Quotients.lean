import Canon.Lemmas.SatakeTheory.Existence.Strata.Vanishing

/-!
# Quotients with given restrictions to strata

Let `J` be a lax section of triangulated categories with strata: an object over each object of the
base, with a map from the transport of one to another for each map of the base.  If its maps over
restrictions to strata are split epimorphisms, and the objects are rigid, then each object of `J`
has a quotient whose restriction to every stratum is the object of `J` there.  Maps out of it are
the maps out of the object of `J` that factor on every stratum.

## Main definitions and results

* `SatakeTheory.Stratification.IsRigid.existsUnique_factor`: maps out of a quotient.
* `SatakeTheory.Stratification.exists_quotient_closed`: a quotient on one closed part.
-/

universe v v' u u'

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.Stratification

variable {O : Type u} [Category.{v} O] {𝒯 : O → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {S : Stratification 𝒯} {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)}

/-- **Maps out of a quotient.**  Let a morphism be a split epimorphism on every stratum.  A morphism
with the same source factors through it, uniquely, as soon as it does on every stratum. -/
theorem IsRigid.existsUnique_factor (h : S.IsRigid 𝒥 𝒩) {X : O} {J A N : 𝒯 X} (hJ : 𝒥 X J)
    (hN : 𝒩 X N) (a : J ⟶ A)
    (ha : ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
      IsSplitEpi ((S.transport r).map a)) (φ : J ⟶ N)
    (hφ : ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
      ∃ ψ, (S.transport r).map a ≫ ψ = (S.transport r).map φ) : ∃! φ' : A ⟶ N, a ≫ φ' = φ := by
  obtain ⟨F, f, δ, hT⟩ := distinguished_cocone_triangle₁ a
  have hF : S.IsRetractOnStrata 𝒥 F := ⟨J, hJ, fun {U} r hr hU => by
    obtain ⟨δ', h'⟩ := S.isExact r hr _ hT
    exact @nonempty_retract_of_isSplitEpi _ _ _ _ _ _ _ _ _ _ _ _ _ h' (ha r hr hU)⟩
  have hfa : f ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hT
  obtain ⟨φ', hφ'⟩ : ∃ φ' : A ⟶ N, φ = a ≫ φ' :=
    Triangle.yoneda_exact₂ _ hT φ (h.eq_zero_of_strata hF hN (f ≫ φ) fun {U} r hr hU => by
      obtain ⟨ψ, hψ⟩ := hφ r hr hU
      rw [Functor.map_comp, ← hψ, ← Functor.map_comp_assoc, hfa, (S.isExact r hr).map_zero,
        zero_comp])
  refine ⟨φ', hφ'.symm, fun φ'' h'' => ?_⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : F⟦(1 : ℤ)⟧ ⟶ N, φ'' - φ' = δ ≫ χ :=
    Triangle.yoneda_exact₃ _ hT (φ'' - φ') (by
      change a ≫ (φ'' - φ') = 0
      rw [Preadditive.comp_sub, h'', hφ', sub_self])
  rw [← sub_eq_zero, hχ, eq_zero_of_negShift (fun φ => h.eq_zero_of_strata hF (h.shift N hN) φ
    (h.eq_zero_of_retract hF hN φ)) χ, comp_zero]

/-- **A quotient on one closed part**: an object can be changed along a map from its restriction to
a closed part, and there only. -/
theorem exists_quotient_closed (S : Stratification 𝒯) {X : O} (e : Σ Y, X ⟶ Y)
    (he : e ∈ S.closed X) {A : 𝒯 X} {K : 𝒯 e.1} (κ : (S.transport e.2).obj A ⟶ K) :
    ∃ (B : 𝒯 X) (b : A ⟶ B) (i : (S.transport e.2).obj B ≅ K),
      (S.transport e.2).map b ≫ i.hom = κ ∧
        ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
          (∃ r' : e.1 ⟶ U, S.restriction r' ∧ e.2 ≫ r' = r) ∨ IsIso ((S.transport r).map b) := by
  obtain ⟨L, adj, hu, hL⟩ := S.exists_leftAdjoint e he
  obtain ⟨F, f, δ, hT⟩ := distinguished_cocone_triangle₁ κ
  let f' : L.obj F ⟶ A := (adj.homEquiv _ _).symm f
  obtain ⟨B, b, δ', hB⟩ := distinguished_cocone_triangle f'
  obtain ⟨δ'', hB'⟩ := S.isExact e.2 (S.restriction_closed e he) _ hB
  have hf : adj.unit.app F ≫ (S.transport e.2).map f' = f :=
    (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply f)
  let η : F ≅ (S.transport e.2).obj (L.obj F) := (asIso adj.unit).app F
  let j := isoTriangleOfIso₁₂ _ _ hT hB' η (Iso.refl _)
    ((Category.comp_id _).trans hf.symm)
  refine ⟨B, b, (Triangle.π₃.mapIso j).symm, ?_,
    fun {U} r hr hU => (hL r hr hU).imp_right fun hr' => ?_⟩
  · have hj : κ ≫ j.hom.hom₃ = (S.transport e.2).map b := j.hom.comm₂.trans (Category.id_comp _)
    exact (Iso.comp_inv_eq (Triangle.π₃.mapIso j)).2 hj.symm
  · obtain ⟨δ₀, h₀⟩ := S.isExact r hr _ hB
    exact (Triangle.isZero₁_iff_isIso₂ _ h₀).1 (hr' _)

/-- A lax section: an object over each object of the base, with maps from its transports. -/
structure LaxSection (S : Stratification 𝒯) where
  /-- The objects. -/
  obj (X : O) : 𝒯 X
  /-- The maps. -/
  map {X Y : O} (f : X ⟶ Y) : (S.transport f).obj (obj X) ⟶ obj Y
  exists_comp {X Y Z : O} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ i : S.transport f ⋙ S.transport g ≅ S.transport (f ≫ g),
      (S.transport g).map (map f) ≫ map g = i.hom.app (obj X) ≫ map (f ≫ g)

/-- A quotient of an object of a lax section restricts on each stratum to the object there. -/
def LaxSection.IsQuotient (J : S.LaxSection) {X : O} {K : 𝒯 X} (q : J.obj X ⟶ K) : Prop :=
  ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
    ∃ θ : (S.transport r).obj K ≅ J.obj U, (S.transport r).map q ≫ θ.hom = J.map r

/-- **Quotients with given restrictions to strata exist.** -/
theorem IsRigid.exists_isQuotient (h : S.IsRigid 𝒥 𝒩) (J : S.LaxSection)
    (hJ : ∀ X, 𝒥 X (J.obj X))
    (hN : ∀ {X : O} {K : 𝒯 X} (q : J.obj X ⟶ K), J.IsQuotient q → 𝒩 X K)
    (hs : ∀ {X U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U → IsSplitEpi (J.map r))
    (ho : ∀ {X U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
      (∃ e ∈ S.closed X, ∃ r' : e.1 ⟶ U, S.restriction r' ∧ e.2 ≫ r' = r) ∨ IsIso (J.map r))
    (X : O) : ∃ (K : 𝒯 X) (q : J.obj X ⟶ K), J.IsQuotient q := by
  induction hn : S.size X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    subst hn
    have key : ∀ l : List (Σ Y, X ⟶ Y), (∀ e ∈ l, e ∈ S.closed X) →
        ∃ (A : 𝒯 X) (a : J.obj X ⟶ A), ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
          (∃ θ : (S.transport r).obj A ≅ J.obj U, (S.transport r).map a ≫ θ.hom = J.map r) ∨
            IsIso ((S.transport r).map a) ∧
              ∀ e ∈ l, ∀ r' : e.1 ⟶ U, S.restriction r' → e.2 ≫ r' ≠ r := by
      intro l
      induction l with
      | nil =>
        exact fun _ => ⟨J.obj X, 𝟙 _, fun r _ _ => Or.inr ⟨inferInstance, fun e he =>
          (List.not_mem_nil he).elim⟩⟩
      | cons e l hi =>
        intro hl
        obtain ⟨A, a, hA⟩ := hi fun e he => hl e (List.mem_cons_of_mem _ he)
        have he := hl e List.mem_cons_self
        have hre := S.restriction_closed e he
        obtain ⟨K, q, hq⟩ := ih _ (S.size_lt e he) e.1 rfl
        -- on strata the map of the lax section factors through the quotient so far
        have hζ : ∀ {U : O} (r : e.1 ⟶ U), S.restriction r → S.IsStratum U →
            ∃ ζ : (S.transport r).obj ((S.transport e.2).obj A) ⟶ J.obj U,
              (S.transport r).map (J.map e.2) ≫ J.map r =
                (S.transport r).map ((S.transport e.2).map a) ≫ ζ := fun {U} r hr hU => by
          obtain ⟨i, hi⟩ := J.exists_comp e.2 r
          have hn := i.hom.naturality a
          dsimp only [Functor.comp_map] at hn
          rcases hA (e.2 ≫ r) (S.comp_mem _ _ hre hr) hU with ⟨θ, hθ⟩ | ⟨h₀, -⟩
          · exact ⟨i.hom.app A ≫ θ.hom, by rw [hi, ← hθ, reassoc_of% hn]⟩
          · exact ⟨i.hom.app A ≫ inv ((S.transport (e.2 ≫ r)).map a) ≫ J.map (e.2 ≫ r), by
              rw [hi, reassoc_of% hn, IsIso.hom_inv_id_assoc]⟩
        have hsa : ∀ {U : O} (r : e.1 ⟶ U), S.restriction r → S.IsStratum U →
            IsSplitEpi ((S.transport r).map ((S.transport e.2).map a)) := fun {U} r hr hU => by
          obtain ⟨i⟩ := S.nonempty_comp e.2 r
          have hr' := S.comp_mem _ _ hre hr
          have : IsSplitEpi ((S.transport (e.2 ≫ r)).map a) := by
            rcases hA _ hr' hU with ⟨θ, hθ⟩ | ⟨h₀, -⟩
            · have := hs _ hr' hU
              rw [← Iso.eq_comp_inv] at hθ
              rw [hθ]
              infer_instance
            · infer_instance
          rw [show (S.transport r).map ((S.transport e.2).map a) =
            i.hom.app _ ≫ (S.transport (e.2 ≫ r)).map a ≫ i.inv.app _ from ?_]
          · infer_instance
          · rw [← i.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
            rfl
        obtain ⟨κ, hκ, -⟩ := h.existsUnique_factor (h.source e.2 hre _ (hJ X)) (hN q hq)
          ((S.transport e.2).map a) hsa (J.map e.2 ≫ q) fun {U} r hr hU => by
            obtain ⟨ζ, hζ⟩ := hζ r hr hU
            obtain ⟨θ, hθ⟩ := hq r hr hU
            exact ⟨ζ ≫ θ.inv, by rw [← reassoc_of% hζ, ← hθ]; simp⟩
        obtain ⟨B, b, i, hi', hb⟩ := S.exists_quotient_closed e he κ
        refine ⟨B, a ≫ b, fun {U} r hr hU => ?_⟩
        by_cases hre' : ∃ r' : e.1 ⟶ U, S.restriction r' ∧ e.2 ≫ r' = r
        · obtain ⟨r', hr', rfl⟩ := hre'
          obtain ⟨j, hj⟩ := J.exists_comp e.2 r'
          obtain ⟨θ, hθ⟩ := hq r' hr' hU
          refine Or.inl ⟨(j.app B).symm ≪≫ (S.transport r').mapIso i ≪≫ θ, ?_⟩
          have hn := j.inv.naturality (a ≫ b)
          dsimp only [Functor.comp_map] at hn
          simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
          have hab : (S.transport e.2).map (a ≫ b) ≫ i.hom = J.map e.2 ≫ q := by
            rw [Functor.map_comp, Category.assoc, hi', hκ]
          rw [reassoc_of% hn, ← Functor.map_comp_assoc (S.transport r'), hab, Functor.map_comp,
            Category.assoc, hθ, hj, Iso.inv_hom_id_app_assoc]
        · have := (hb r hr hU).resolve_left hre'
          rcases hA r hr hU with ⟨θ, hθ⟩ | ⟨h₀, h₁⟩
          · exact Or.inl ⟨(asIso ((S.transport r).map b)).symm ≪≫ θ, by simp [hθ]⟩
          · exact Or.inr ⟨by rw [Functor.map_comp]; infer_instance, fun e' he' r' hr' h' => by
              rcases List.mem_cons.1 he' with rfl | he'
              · exact hre' ⟨r', hr', h'⟩
              · exact h₁ e' he' r' hr' h'⟩
    obtain ⟨A, a, hA⟩ := key (S.closed X) fun _ => id
    refine ⟨A, a, fun {U} r hr hU => ?_⟩
    rcases hA r hr hU with hθ | ⟨h₀, h₁⟩
    · exact hθ
    · have := (ho r hr hU).resolve_left fun ⟨e, he, r', hr', h'⟩ => h₁ e he r' hr' h'
      exact ⟨(asIso ((S.transport r).map a)).symm ≪≫ asIso (J.map r), by simp⟩

end SatakeTheory.Stratification
