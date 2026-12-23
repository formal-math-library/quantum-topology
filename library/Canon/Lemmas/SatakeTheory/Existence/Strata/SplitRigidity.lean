import Canon.Lemmas.SatakeTheory.Existence.Strata.ClosedParts

/-!
# Rigidity tested after morphisms that split on strata

Let each object `N` of a class have a morphism to another object that is a split monomorphism on
every stratum.  Maps to `N` that are zero on the open parts are then zero as soon as they are so
after this morphism.  For `N` is an iterated extension of objects supported on one stratum, and for
these the morphism is itself a split monomorphism.

## Main definitions and results

* `SatakeTheory.Stratification.SplitsOnStrata`: morphisms that split on strata.
* `SatakeTheory.Stratification.IsRigid.of_splitsOnStrata`: the criterion.
-/

universe v v' u u'

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.Stratification

variable {O : Type u} [Category.{v} O] {𝒯 : O → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  (S : Stratification 𝒯) {X Y : O}

/-- Restriction along a map is restriction after a functor. -/
def FactorsThrough (C : 𝒯 X ⥤ 𝒯 Y) {U : O} (r : X ⟶ U) : Prop :=
  ∃ r' : Y ⟶ U, S.restriction r' ∧ Nonempty (C ⋙ S.transport r' ≅ S.transport r)

/-- Restriction to a closed part, to a closed part of it, and so on. -/
structure IsClosedRestriction (C : 𝒯 X ⥤ 𝒯 Y) : Prop where
  isExact : IsExactFunctor C
  exists_comp {U : O} (r' : Y ⟶ U) (hr' : S.restriction r') :
    ∃ r : X ⟶ U, S.restriction r ∧ Nonempty (C ⋙ S.transport r' ≅ S.transport r)
  exists_leftAdjoint : ∃ (L : 𝒯 Y ⥤ 𝒯 X) (adj : L ⊣ C), IsIso adj.unit ∧
    ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
      S.FactorsThrough C r ∨ ∀ B, IsZero ((S.transport r).obj (L.obj B))

/-- An object is supported on a closed part. -/
def IsSupportedOn (C : 𝒯 X ⥤ 𝒯 Y) (A : 𝒯 X) : Prop :=
  ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
    S.FactorsThrough C r ∨ IsZero ((S.transport r).obj A)

/-- A morphism is a monomorphism on strata, hence a split one, and its target vanishes where its
source does. -/
def SplitsOnStrata {N N' : 𝒯 X} (η : N ⟶ N') : Prop :=
  ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U → Mono ((S.transport r).map η) ∧
    (IsZero ((S.transport r).obj N) → IsZero ((S.transport r).obj N'))

theorem isClosedRestriction_id (X : O) : S.IsClosedRestriction (𝟭 (𝒯 X)) where
  isExact T hT := ⟨T.mor₃, hT⟩
  exists_comp r' hr' := ⟨r', hr', ⟨Functor.leftUnitor _⟩⟩
  exists_leftAdjoint := ⟨𝟭 _, Adjunction.id, inferInstance,
    fun r hr _ => .inl ⟨r, hr, ⟨Functor.leftUnitor _⟩⟩⟩

variable {S} {C : 𝒯 X ⥤ 𝒯 Y}

namespace IsClosedRestriction

variable (hC : S.IsClosedRestriction C)

include hC

/-- A closed part of a closed part. -/
theorem comp {e : Σ Z, Y ⟶ Z} (he : e ∈ S.closed Y) :
    S.IsClosedRestriction (C ⋙ S.transport e.2) where
  isExact := hC.isExact.comp (S.isExact e.2 (S.restriction_closed e he))
  exists_comp r' hr' := by
    obtain ⟨i⟩ := S.nonempty_comp e.2 r'
    obtain ⟨r, hr, ⟨j⟩⟩ := hC.exists_comp (e.2 ≫ r')
      (S.comp_mem _ _ (S.restriction_closed e he) hr')
    exact ⟨r, hr, ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft C i ≪≫ j⟩⟩
  exists_leftAdjoint := by
    obtain ⟨L, adj, hu, hL⟩ := hC.exists_leftAdjoint
    obtain ⟨L', adj', hu', hL'⟩ := S.exists_leftAdjoint e he
    have h₁ := adj.fullyFaithfulLOfIsIsoUnit
    have h₂ := adj'.fullyFaithfulLOfIsIsoUnit
    have := (h₂.comp h₁).full
    have := (h₂.comp h₁).faithful
    refine ⟨L' ⋙ L, adj'.comp adj, inferInstance, fun {U} r hr hU => ?_⟩
    rcases hL r hr hU with ⟨r', hr', ⟨i⟩⟩ | h
    · rcases hL' r' hr' hU with ⟨r'', hr'', rfl⟩ | h
      · obtain ⟨j⟩ := S.nonempty_comp e.2 r''
        exact .inl ⟨r'', hr'', ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft C j ≪≫ i⟩⟩
      · exact .inr fun B => (h B).of_iso ((i.app _).symm ≪≫ (S.transport r').mapIso
          ((asIso adj.unit).app (L'.obj B)).symm)
    · exact .inr fun B => h _

/-- **Morphisms from an object supported on a closed part** are those there. -/
theorem bijective_map {A : 𝒯 X} (hA : S.IsSupportedOn C A) (B : 𝒯 X) :
    Function.Bijective (C.map : (A ⟶ B) → (C.obj A ⟶ C.obj B)) := by
  obtain ⟨L, adj, hu, hL⟩ := hC.exists_leftAdjoint
  have hε : IsIso (C.map (adj.counit.app A)) :=
    IsIso.of_isIso_fac_left (adj.right_triangle_components A)
  have : IsIso (adj.counit.app A) := by
    obtain ⟨G, g, δ, hG⟩ := distinguished_cocone_triangle (adj.counit.app A)
    refine (Triangle.isZero₃_iff_isIso₁ _ hG).1 (S.isZero_of_strata _ fun {U} r hr hU => ?_)
    have key : S.FactorsThrough C r → IsZero ((S.transport r).obj G) := fun ⟨r', hr', ⟨i⟩⟩ => by
      obtain ⟨δ', h'⟩ := hC.isExact _ hG
      exact ((S.isExact r' hr').isZero (Triangle.isZero₃_of_isIso₁ _ h' hε)).of_iso (i.app G).symm
    refine (hA r hr hU).elim key fun h => (hL r hr hU).elim key fun h' => ?_
    obtain ⟨δ', h''⟩ := S.isExact r hr _ hG
    exact Triangle.isZero₃_of_isIso₁ _ h'' ((h' _).isIso h _)
  have h : (C.map : (A ⟶ B) → (C.obj A ⟶ C.obj B)) =
      fun φ => adj.homEquiv _ _ (adj.counit.app A ≫ φ) := funext fun φ => by
    simp [adj.homEquiv_unit]
  rw [h]
  exact (adj.homEquiv _ _).bijective.comp ⟨fun φ ψ h => (cancel_epi _).1 h, fun φ =>
    ⟨inv (adj.counit.app A) ≫ φ, by simp⟩⟩

/-- Objects without values on the closed parts of a closed part come from its open parts. -/
theorem bijective_toOpen {A B : 𝒯 X} (hA : S.IsSupportedOn C A)
    (hB : ∀ e ∈ S.closed Y, IsZero ((S.transport e.2).obj (C.obj B))) :
    Function.Bijective fun (φ : A ⟶ B) (a : S.Part Y) => (S.transport (S.toOpen a)).map (C.map φ) :=
  (S.bijective_toOpen _ hB _).comp (hC.bijective_map hA B)

/-- **On one stratum** a morphism that splits on strata is a split monomorphism. -/
theorem isSplitMono {N N' : 𝒯 X} (hN : S.IsSupportedOn C N)
    (h₀ : ∀ e ∈ S.closed Y, IsZero ((S.transport e.2).obj (C.obj N))) {η : N ⟶ N'}
    (hη : S.SplitsOnStrata η) : IsSplitMono η := by
  have hN' : S.IsSupportedOn C N' := fun r hr hU => (hN r hr hU).imp_right (hη r hr hU).2
  have key : ∀ a : S.Part Y, ∃ ρ : (S.transport (S.toOpen a)).obj (C.obj N') ⟶
      (S.transport (S.toOpen a)).obj (C.obj N),
        (S.transport (S.toOpen a)).map (C.map η) ≫ ρ = 𝟙 _ := fun a => by
    obtain ⟨r, hr, ⟨i⟩⟩ := hC.exists_comp _ (S.restriction_toOpen a)
    have := (hη r hr (S.isStratum_openPart a)).1
    have := isSplitMono_of_mono ((S.transport r).map η)
    have h := i.hom.naturality η
    dsimp only [Functor.comp_map] at h
    exact ⟨i.hom.app N' ≫ retraction ((S.transport r).map η) ≫ i.inv.app N, by
      rw [reassoc_of% h]; simp⟩
  choose ρ hρ using key
  obtain ⟨p, hp⟩ := (hC.bijective_toOpen hN' h₀).2 ρ
  have hp := congrFun hp
  exact ⟨⟨p, (hC.bijective_toOpen hN h₀).1 (funext fun a => by simp [hp, hρ])⟩⟩

end IsClosedRestriction

variable (S) in
/-- A class of objects contains those that are zero, or like one of its objects, on each stratum. -/
def IsClosedOnStrata (𝒩 : ∀ X, ObjectProperty (𝒯 X)) : Prop :=
  ∀ {X : O} {N N' : 𝒯 X}, 𝒩 X N → S.IsPartOf N' N → 𝒩 X N'

variable {𝒩 : ∀ X, ObjectProperty (𝒯 X)}

/-- **Morphisms to objects of a class**, by induction over the strata. -/
theorem IsClosedRestriction.eq_zero_of_toOpen (h𝒩 : S.IsClosedOnStrata 𝒩) {J : 𝒯 X}
    (hη : ∀ N : 𝒯 X, 𝒩 X N → ∃ (N' : 𝒯 X) (η : N ⟶ N'), S.SplitsOnStrata η ∧
      ∀ φ : J ⟶ N, (∀ a, (S.transport (S.toOpen a)).map φ = 0) → φ ≫ η = 0)
    (hC : S.IsClosedRestriction C) {N : 𝒯 X} (hN : 𝒩 X N) (hNC : S.IsSupportedOn C N) (φ : J ⟶ N)
    (hφ : ∀ a, (S.transport (S.toOpen a)).map φ = 0) : φ = 0 := by
  induction hn : S.size Y using Nat.strong_induction_on generalizing Y N with
  | _ n ih =>
    subst hn
    have key : ∀ l : List (Σ Z, Y ⟶ Z), ∀ {N : 𝒯 X}, 𝒩 X N → S.IsSupportedOn C N →
        (∀ e ∈ S.closed Y, e ∈ l ∨ IsZero ((S.transport e.2).obj (C.obj N))) → ∀ φ : J ⟶ N,
          (∀ a, (S.transport (S.toOpen a)).map φ = 0) → φ = 0 := by
      intro l
      induction l with
      | nil =>
        intro N hN hNC h₀ φ hφ
        obtain ⟨N', η, hη, h⟩ := hη N hN
        have := hC.isSplitMono hNC (fun e he => (h₀ e he).resolve_left List.not_mem_nil) hη
        exact (cancel_mono η).1 ((h φ hφ).trans zero_comp.symm)
      | cons e l hi =>
        intro N hN hNC h₀ φ hφ
        by_cases he : e ∈ S.closed Y
        swap
        · exact hi hN hNC (fun e' he' => (h₀ e' he').imp_left fun h =>
            (List.mem_cons.1 h).resolve_left fun h' : e' = e => he (h' ▸ he')) φ hφ
        have hC' := hC.comp he
        obtain ⟨L, adj, hu, hL⟩ := hC'.exists_leftAdjoint
        let ε := adj.counit.app N
        obtain ⟨G, g, δ, hG⟩ := distinguished_cocone_triangle ε
        have hε : IsIso ((C ⋙ S.transport e.2).map ε) :=
          IsIso.of_isIso_fac_left (adj.right_triangle_components N)
        have hr : ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
            (S.FactorsThrough (C ⋙ S.transport e.2) r ∧ IsIso ((S.transport r).map ε) ∧
              IsZero ((S.transport r).obj G)) ∨
            (IsZero ((S.transport r).obj (L.obj ((C ⋙ S.transport e.2).obj N))) ∧
              IsIso ((S.transport r).map g)) := fun {U} r hr hU => by
          obtain ⟨δ', h'⟩ := S.isExact r hr _ hG
          refine (hL r hr hU).imp (fun h => ⟨h, ?_⟩) fun h =>
            ⟨h _, (Triangle.isZero₁_iff_isIso₂ _ h').1 (h _)⟩
          obtain ⟨r', hr', ⟨i⟩⟩ := h
          have h : IsIso ((S.transport r).map ε) := (NatIso.isIso_map_iff i ε).1
            (inferInstanceAs (IsIso ((S.transport r').map ((C ⋙ S.transport e.2).map ε))))
          exact ⟨h, Triangle.isZero₃_of_isIso₁ _ h' h⟩
        have hGN : S.IsPartOf G N := fun r h hU => (hr r h hU).symm.imp
          (fun ⟨_, h⟩ => ⟨(asIso ((S.transport r).map g)).symm⟩) fun h => h.2.2
        have hG0 : ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
            IsZero ((S.transport r).obj N) → IsZero ((S.transport r).obj G) := fun r h hU h₀ =>
          (hGN r h hU).elim (fun ⟨i⟩ => h₀.of_iso i) id
        have hφg : φ ≫ g = 0 := hi (h𝒩 hN hGN) (fun r h hU => (hNC r h hU).imp_right (hG0 r h hU))
          (fun e' he' => (h₀ e' he').elim (fun h => (List.mem_cons.1 h).symm.imp_right fun h => by
            subst h
            obtain ⟨δ', h'⟩ := hC'.isExact _ hG
            exact Triangle.isZero₃_of_isIso₁ _ h' hε) fun h => .inr <|
              S.isZero_of_strata _ fun r' hr' hU => by
                obtain ⟨r, hr, ⟨i⟩⟩ := (hC.comp he').exists_comp r' hr'
                exact (hG0 r hr hU (((S.isExact r' hr').isZero h).of_iso (i.app N).symm)).of_iso
                  (i.app G)) (φ ≫ g) fun a => by rw [Functor.map_comp, hφ, zero_comp]
        obtain ⟨χ, rfl⟩ : ∃ χ, φ = χ ≫ ε := Triangle.coyoneda_exact₂ _ hG φ hφg
        rw [ih _ (S.size_lt e he) hC' (h𝒩 hN fun r h hU => (hr r h hU).imp
          (fun h => ⟨@asIso _ _ _ _ _ h.2.1⟩) And.left) (fun r h hU => (hr r h hU).imp (fun h => h.1)
            fun h => h.1) χ (fun a => ?_) rfl, zero_comp]
        rcases hr _ (S.restriction_toOpen a) (S.isStratum_openPart a) with ⟨-, h, -⟩ | ⟨h, -⟩
        · have := hφ a
          rw [Functor.map_comp] at this
          exact (cancel_mono _).1 (this.trans zero_comp.symm)
        · exact h.eq_of_tgt _ _
    exact key (S.closed Y) hN hNC (fun e he => .inl he) φ hφ

/-- **Rigidity, tested after morphisms that split on strata.** -/
theorem IsRigid.of_splitsOnStrata {𝒥 : ∀ X, ObjectProperty (𝒯 X)} (h𝒩 : S.IsClosedOnStrata 𝒩)
    (source : ∀ {X Y : O} (f : X ⟶ Y), S.restriction f → ∀ J, 𝒥 X J → 𝒥 Y ((S.transport f).obj J))
    (target : ∀ {X Y : O} (f : X ⟶ Y), S.restriction f → ∀ N, 𝒩 X N → 𝒩 Y ((S.transport f).obj N))
    (shift : ∀ {X : O} (N : 𝒯 X), 𝒩 X N → 𝒩 X (N⟦(-1 : ℤ)⟧))
    (hη : ∀ {X : O} (N : 𝒯 X), 𝒩 X N → ∃ (N' : 𝒯 X) (η : N ⟶ N'), S.SplitsOnStrata η ∧
      ∀ {J : 𝒯 X}, 𝒥 X J → ∀ φ : J ⟶ N, (∀ a, (S.transport (S.toOpen a)).map φ = 0) → φ ≫ η = 0)
    (h₀ : ∀ {U : O}, S.IsStratum U → ∀ {J N : 𝒯 U}, 𝒥 U J → 𝒩 U N → ∀ φ : J ⟶ N⟦(-1 : ℤ)⟧, φ = 0) :
    S.IsRigid 𝒥 𝒩 where
  source := source
  target := target
  shift := shift
  eq_zero_of_isStratum := h₀
  eq_zero_of_toOpen hJ hN φ hφ := (S.isClosedRestriction_id _).eq_zero_of_toOpen h𝒩
    (fun N hN => (hη N hN).imp fun _ ⟨η, h, h'⟩ => ⟨η, h, h' hJ⟩) hN
    (fun r hr _ => .inl ⟨r, hr, ⟨Functor.leftUnitor _⟩⟩) φ hφ

end SatakeTheory.Stratification
