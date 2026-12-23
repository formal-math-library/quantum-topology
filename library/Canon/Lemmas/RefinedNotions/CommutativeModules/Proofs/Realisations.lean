import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.LiftCones
import Canon.Lemmas.InfinityCat.Proofs.ModuleColimits.BarCone

/-!
# Geometric realisations of modules over a commutative algebra

Let `q` be a symmetric monoidal infinity-category with geometric realisations that the tensor
product preserves in each variable, and `A` a commutative algebra object.  A simplicial tuple of
modules over `A` has a geometric realisation, and its underlying tuple is the realisation of the
underlying tuples.  At a semi-inert map the members outside the image are copies of `A`, and the
realisation of a constant simplicial object is its value (compare Lurie, *Higher algebra*,
Corollary 4.2.3.5).

## Main results

* `InfinityCat.commutativeModulesOver.exists_colimitCone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace SemiInertAlong

open KanExtension commutativeModulesOver

variable {s T : FinPtd.{u}}

/-- The pointed set `s` at all objects of a cone on the simplex category. -/
abbrev constant (s : FinPtd.{u}) : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ FinPtd.{u} :=
  (Functor.const _).obj s

/-- A semi-inert map out of `s` at all objects of the cone. -/
def atMap (α : s ⟶ T) (hα : FinPtd.IsSemiInert α) :
    Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ SemiInertAlong (constant s) where
  obj x := ⟨{ left := x, right := T, hom := α }, hα⟩
  map f := ObjectProperty.homMk
    { left := f
      right := 𝟙 T
      w := (Category.id_comp α).trans (Category.comp_id α).symm }
  map_id _ := rfl
  map_comp _ _ := ObjectProperty.hom_ext _ (CommaMorphism.ext rfl (Category.id_comp _).symm)

/-- It is cofinal below its apex. -/
theorem isCofinal_toBelow_atMap {α : s ⟶ T} (hα : FinPtd.IsSemiInert α)
    {b : SemiInertAlong (constant s)} (e : (atMap α hα).obj (.right 0) ≅ b) :
    IsCofinal (nerveMap (toBelow (P := isBaseMap) (atMap α hα) (fun x ↦ ⟨x, rfl⟩) e.hom)) := by
  refine isCofinal_toBelow_of_cuts _ _ e fun a ha t ↦ ?_
  obtain ⟨⟨x, U, σ⟩, hσ⟩ := a
  obtain ⟨X₀, hx⟩ := ha
  change x = Join.left X₀ at hx
  subst hx
  refine ⟨X₀.unop.shape 0, Empty, inferInstance, fun X ↦
    { toFun := fun f ↦ (leftHomEquiv X₀ X f.1.hom.left, Empty.rec)
      invFun := fun f ↦ ⟨ObjectProperty.homMk
        { left := (leftHomEquiv X₀ X).symm f.1
          right := t.hom.right
          w := t.hom.w }, ObjectProperty.hom_ext _
            (CommaMorphism.ext (Subsingleton.elim
              (α := (Join.left X₀ : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ Join.right 0) _ _)
                (Category.comp_id _))⟩
      left_inv := fun f ↦ Subtype.ext (ObjectProperty.hom_ext _ (CommaMorphism.ext
        ((leftHomEquiv X₀ X).symm_apply_apply _)
        ((congrArg (fun φ ↦ φ.hom.right) f.2).symm.trans (Category.comp_id _))))
      right_inv := fun f ↦ Prod.ext ((leftHomEquiv X₀ X).apply_symm_apply _)
        (Subsingleton.elim _ _) }, fun g f hf ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩

/-- The cone at its apex restricts to it. -/
theorem mapPair_toBelow_comp_cone {α : s ⟶ T} (hα : FinPtd.IsSemiInert α) :
    Join.mapPair (toBelow (P := isBaseMap) (atMap α hα) (fun x ↦ ⟨x, rfl⟩) (𝟙 _)) (𝟭 (Fin 1)) ⋙
      KanExtension.cone isBaseMap (ComposableArrows.mk₀ ((atMap α hα).obj (.right 0))) =
        atMap α hα := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y f ↦ ?_
  · rcases x with x | j
    · rfl
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  · cases f with
    | left x y f => rfl
    | right i j f =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    | edge x j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl

/-- The cone at its apex is a colimit cone if it is one. -/
theorem isColimitOver_cone_iff {C : SSet.{u}} {q : C ⟶ NFin.{u}} (hq : IsCoCartesianFibration q)
    {α : s ⟶ T} (hα : FinPtd.IsSemiInert α)
    (F : nerve (Join (Below isBaseMap ((atMap α hα).obj (.right 0))) (Fin 1)) ⟶ C)
    (G : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ C)
    (h : nerveMap (Join.mapPair (toBelow (P := isBaseMap) (atMap α hα) (fun x ↦ ⟨x, rfl⟩) (𝟙 _))
      (𝟭 (Fin 1))) ≫ F = G) :
    NerveCone.IsColimitOver q F ↔ NerveCone.IsColimitOver q G := by
  rw [← h]
  exact (NerveCone.isColimitOver_restrictIndex_iff (p := q)
    (isCofinal_toBelow_atMap hα (Iso.refl _)) hq F).symm

end SemiInertAlong

namespace commutativeModulesOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

open SemiInertAlong KanExtension NerveCone

/-- The chains in the rim of a cone with one vertex are those of the index category. -/
theorem exists_hom_rim {K : Type u} [Category.{0} K] {X : SSet.{u}} (d : nerve K ⟶ X) :
    ∃ f : (rim K 0 : SSet.{u}) ⟶ X, ∀ n (x : (rim K 0 : SSet.{u}).obj n),
      ∃ y, (nerveMap (Join.inclLeft K (Fin 1))).app n y = x.1 ∧ f.app n x = d.app n y := by
  have hle : rim K 0 ≤ chainsIn (fun b : (Join K (Fin 1))ᵒᵖ ↦ isBase b.unop) := by
    rintro n x ⟨l, hl⟩ i
    change isBase ((x : ComposableArrows (Join K (Fin 1)) n.unop.len).obj i)
    rcases hx : (x : ComposableArrows (Join K (Fin 1)) n.unop.len).obj i with a | j
    · exact ⟨a, rfl⟩
    · exact absurd (hx.trans (congrArg Join.right (Subsingleton.elim (α := Fin 1) j l))) (hl i)
  refine ⟨Subcomplex.homOfLE hle ≫ inv toChainsIn ≫ d, fun n x ↦
    ⟨(inv toChainsIn : _ ⟶ nerve K).app n ((Subcomplex.homOfLE hle).app n x), ?_, rfl⟩⟩
  exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app
    (IsIso.inv_hom_id (toChainsIn (K := K))) n) ((Subcomplex.homOfLE hle).app n x))

variable [hsm : IsSymmetricMonoidal q]
  (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)

include hq

/-- **Simplicial tuples of modules have realisations, and forgetting the action keeps them.** -/
theorem exists_colimitCone (s : FinPtd.{u})
    (d : nerve (DeltaN.{u} 1)ᵒᵖ ⟶ (commutativeModulesOver q A : SSet.{u}))
    (hd : d ≫ proj q A = SSet.const (nerveEquiv.symm s)) :
    ∃ c : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ (commutativeModulesOver q A : SSet.{u}),
      nerveMap (Join.inclLeft _ (Fin 1)) ≫ c = d ∧
      c ≫ proj q A = SSet.const (nerveEquiv.symm s) ∧ IsColimitOver (proj q A) c ∧
      IsColimitOver q (c ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.forget q) := by
  have := hsm.isCoCartesianFibration.1
  let K := (DeltaN.{u} 1)ᵒᵖ
  let γ := constant s
  have hγ : chain γ = SSet.const (nerveEquiv.symm s) := nerveMap_const _
  obtain ⟨f, hf⟩ := exists_hom_rim d
  have hfp : f ≫ proj q A = (rim K 0).ι ≫ chain γ := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨y, hy, h⟩ := hf n x
    refine (congrArg ((proj q A).app n) h).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hd n) y).trans ?_
    rw [hγ]
    rfl
  obtain ⟨G₁, hG₁, hrim, hnull⟩ := exists_lowExtension γ f hfp
  let R := rimPart γ ⊔ lowPart γ
  have hR : R ≤ lowPart γ := sup_le (fun n x ⟨l, hl⟩ i ↦ Or.inr (by
    rcases h : ((x : ComposableArrows (SemiInertAlong γ) n.unop.len).obj i).obj.left with a | j
    · exact ⟨a, rfl⟩
    · exact absurd (h.trans (congrArg Join.right (Subsingleton.elim (α := Fin 1) j l))) (hl i)))
    le_rfl
  obtain ⟨G, hG, hGq, hGc⟩ := exists_extension_single.{0, u} (q := q) (Y := isBaseMap) R
    (fun x hx ↦ Or.inl ⟨0, fun i hi ↦ by
      obtain ⟨a, ha⟩ := hx i
      exact absurd (ha.symm.trans hi) (by simp)⟩)
    (fun m x h₀ hx ↦ by
      rintro n _ ⟨z, rfl⟩
      refine Or.inr fun i ↦ ?_
      change FinPtd.IsNull ((KanExtension.cone isBaseMap x).obj ((z : ComposableArrows
          (Join (Below isBaseMap (x.obj 0)) (Fin (m + 1))) _).obj i)).obj.hom ∨
        ∃ a, ((KanExtension.cone isBaseMap x).obj ((z : ComposableArrows _ _).obj i)).obj.left =
          Join.left a
      rcases (z : ComposableArrows (Join (Below isBaseMap (x.obj 0)) (Fin (m + 1))) _).obj i
        with a | j
      · exact Or.inr a.left.property
      · refine Or.inl ((hR _ hx j).resolve_right fun ⟨a, ha⟩ ↦ h₀ ?_)
        exact exists_left_of_hom (x.map (homOfLE (Fin.zero_le j))).hom.left ha)
    G₁ (ends γ) hG₁ (fun b hb ↦ by
      obtain ⟨⟨l, T, α⟩, hα⟩ := b
      rcases l with a | j
      · exact absurd ⟨a, rfl⟩ hb
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      let b : SemiInertAlong γ := ⟨{ left := .right 0, right := T, hom := α }, hα⟩
      have hcof := isCofinal_toBelow_atMap hα (Iso.refl b)
      let κ : nerve (Join (Below isBaseMap b) (Fin 1)) ⟶ nerve (SemiInertAlong γ) :=
        nerveMap (KanExtension.cone isBaseMap (ComposableArrows.mk₀ b))
      by_cases hα₀ : FinPtd.IsNull α
      · have hle : Subcomplex.range κ ≤ R := by
          rintro n _ ⟨z, rfl⟩
          refine Or.inr fun i ↦ ?_
          change FinPtd.IsNull ((KanExtension.cone isBaseMap (ComposableArrows.mk₀ b)).obj
              ((z : ComposableArrows (Join (Below isBaseMap b) (Fin 1)) _).obj i)).obj.hom ∨
            ∃ a, ((KanExtension.cone isBaseMap (ComposableArrows.mk₀ b)).obj
              ((z : ComposableArrows _ _).obj i)).obj.left = Join.left a
          rcases (z : ComposableArrows (Join (Below isBaseMap b) (Fin 1)) _).obj i with a | j
          · exact Or.inr a.left.property
          · exact Or.inl hα₀
        refine ⟨Subcomplex.lift κ hle ≫ G₁, by rw [Category.assoc, hG₁]; rfl, ?_, fun n x hx ↦ rfl⟩
        refine (isColimitOver_cone_iff hsm.isCoCartesianFibration hα _ _ ?_).2
          (isColimitOver_const_of_isCompatible hq
            ((algebraSection q A).app _ (nerveEquiv.symm T)))
        refine Eq.trans ?_ (SSet.const_comp (nerveEquiv.symm T) (algebraSection q A))
        refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
        have hz : (nerveMap (atMap α hα)).app n z ∈ (nullPart γ).obj n := fun i ↦ hα₀
        refine (congrArg (G₁.app n) (Subtype.ext ?_)).trans
          ((hnull n _ hz).trans (congrArg ((algebraSection q A).app n) ?_))
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (congrArg nerveMap (mapPair_toBelow_comp_cone hα)) n) z
        · exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
      · obtain ⟨F, hF, hFq, hFc⟩ := NerveCone.exists_isColimitOver_of_isCompatible (q := q)
          (K := Below isBaseMap b) hcof hq
          (KanExtension.cone isBaseMap (ComposableArrows.mk₀ b) ⋙ target γ)
          (Subcomplex.lift (nerveMap (Join.inclLeft _ _) ≫ κ) (by
            rintro n _ ⟨z, rfl⟩
            exact Or.inr fun i ↦ Or.inr
              ((z : ComposableArrows (Below isBaseMap b) _).obj i).left.property) ≫ G₁) (by
            rw [Category.assoc, hG₁]
            rfl)
        refine ⟨F, hFq, hFc, fun n x hx ↦ ?_⟩
        obtain ⟨y, rfl⟩ := exists_comp_inclLeft_eq
          (x : ComposableArrows (Join (Below isBaseMap b) (Fin 1)) n.unop.len) fun i ↦ by
            rcases hi : (x : ComposableArrows _ n.unop.len).obj i with a | j
            · exact ⟨a, rfl⟩
            · have hbi :
                  (κ.app n x : ComposableArrows (SemiInertAlong γ) n.unop.len).obj i = b := by
                change (KanExtension.cone isBaseMap (ComposableArrows.mk₀ b)).obj
                  ((x : ComposableArrows _ n.unop.len).obj i) = b
                rw [hi]
                rfl
              rcases hR _ hx i with h | ⟨a, ha⟩
              · exact (hα₀ ((congrArg (fun a : SemiInertAlong γ ↦
                  FinPtd.IsNull a.obj.hom) hbi).mp h)).elim
              · exact absurd ((congrArg (fun a : SemiInertAlong γ ↦ a.obj.left) hbi).symm.trans ha)
                  (by simp [b])
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hF n) y)
  have hcone : ∀ {T : FinPtd.{u}} {α : s ⟶ T} (hα : FinPtd.IsSemiInert α),
      IsColimitOver q (nerveMap (atMap α hα) ≫ G) := fun {T α} hα ↦
    (isColimitOver_cone_iff hsm.isCoCartesianFibration hα _ _
      (congrArg (· ≫ G) (congrArg nerveMap (mapPair_toBelow_comp_cone hα)))).1
        (hGc _ fun ⟨a, ha⟩ ↦ by cases ha)
  have hGrim : ∀ n (z : (nerve (SemiInertAlong γ)).obj n) (hz : z ∈ (rimPart γ).obj n) h',
      G.app n z = commutativeModules.value (f.app n ⟨(nerveMap (base γ)).app n z, hz⟩).1
        ((nerveMap (toArrows γ)).app n z) h' := fun n z hz h' ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app hG n) ⟨z, Or.inl hz⟩).trans (hrim n z hz h')
  have hleft : ∀ (t : (nerve (Join K (Fin 1))) _⦋0⦌) (_ : t ∈ (rim K 0).obj (op ⦋0⦌))
      (z : (nerve (SemiInertAlong γ)) _⦋1⦌), (nerveMap (base γ)).app _ z = (nerve _).σ 0 t →
        NFin.IsInertEdge ((ends γ).app _ z) → IsCoCartesianEdge q (G.app _ z) := by
    intro t ht z hz hi
    have hz' : z ∈ (rimPart γ).obj (op ⦋1⦌) :=
      (congrArg (· ∈ (rim K 0).obj (op ⦋1⦌)) hz).mpr ((rim K 0).map _ ht)
    have hft : (f.app _ ⟨(nerveMap (base γ)).app _ z, hz'⟩).1 =
        (commutativeModules q).σ 0 (f.app _ ⟨t, ht⟩).1 :=
      (congrArg (fun y ↦ (f.app (op ⦋1⦌) y).1) (Subtype.ext hz)).trans
        (congrArg Subtype.val (NatTrans.naturality_apply f (SimplexCategory.σ 0).op ⟨t, ht⟩))
    exact (congrArg (IsCoCartesianEdge q) ((hGrim _ z hz'
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfp _) ⟨_, hz'⟩)).trans
        (commutativeModules.value_congr hft rfl _))).mpr
      (commutativeModules.isCoCartesianEdge_value _ _ hi _)
  have hinert : ∀ (t : (nerve (Join K (Fin 1))) _⦋0⦌) (z : (nerve (SemiInertAlong γ)) _⦋1⦌),
      (nerveMap (base γ)).app _ z = (nerve _).σ 0 t →
        NFin.IsInertEdge ((ends γ).app _ z) → IsCoCartesianEdge q (G.app _ z) := by
    intro t z hz hi
    by_cases ht : t ∈ (rim K 0).obj (op ⦋0⦌)
    · exact hleft t ht z hz hi
    obtain ⟨⟨⟨l, T, α⟩, hα⟩, ⟨⟨l', T', α'⟩, hα'⟩, g, rfl⟩ := ComposableArrows.mk₁_surjective
      (z : ComposableArrows (SemiInertAlong γ) 1)
    have ht₀ : (t : ComposableArrows (Join K (Fin 1)) 0).obj 0 = Join.right 0 := by
      by_contra h
      refine ht ⟨0, fun i ↦ ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact h
    obtain rfl : l = Join.right 0 :=
      (congrArg (fun y : ComposableArrows (Join K (Fin 1)) 1 ↦ y.obj 0) hz).trans ht₀
    obtain rfl : l' = Join.right 0 :=
      (congrArg (fun y : ComposableArrows (Join K (Fin 1)) 1 ↦ y.obj 1) hz).trans ht₀
    let τ : atMap α hα ⟶ atMap α' hα' :=
      { app := fun x ↦ ObjectProperty.homMk { left := 𝟙 x, right := g.hom.right, w := g.hom.w }
        naturality := fun x y h ↦ ObjectProperty.hom_ext _ (CommaMorphism.ext
          ((Category.comp_id h).trans (Category.id_comp h).symm)
          ((Category.id_comp g.hom.right).trans (Category.comp_id g.hom.right).symm)) }
    have key := NerveCone.isCoCartesianEdge_app_apex (K := K) (D := FinPtd.{u}) (p := q) τ
      hsm.isCoCartesianFibration G (hcone hα) (hcone hα') fun k ↦
        hleft (nerveEquiv.symm (Join.left k)) ⟨0, fun i h ↦ by cases h⟩ _ ?_ hi
    · refine (congrArg (fun e ↦ IsCoCartesianEdge q (G.app _ (ComposableArrows.mk₁ e))) ?_).mpr key
      exact ObjectProperty.hom_ext _ (CommaMorphism.ext
        ((NerveCone.hom_right_subsingleton (r := 0) (Join.right 0) 0).elim _ _) rfl)
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨φ, hφ, hφA, hφG⟩ := exists_ofFamily (q := q) (γ := γ) (SSet.const A) G hGq
    (fun n z hz ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app hG n)
      ⟨z, Or.inr fun i ↦ Or.inl (hz i)⟩).trans (hnull n z hz)) hinert
  have hval : values (Subcomplex.lift φ (range_le q A φ hφA)) hφ = G :=
    SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ hφG n z _
  refine ⟨Subcomplex.lift φ (range_le q A φ hφA), ?_, hφ.trans hγ, ?_, ?_⟩
  · refine (cancel_mono (commutativeModulesOver q A).ι).1 ?_
    refine commutativeModules.hom_ext_value ?_ ?_ fun n k t hx hy ↦ ?_
    · exact (congrArg (nerveMap (Join.inclLeft K (Fin 1)) ≫ ·) (hφ.trans hγ)).trans
        ((SSet.comp_const _ _).trans hd.symm)
    · refine (congrArg (nerveMap (Join.inclLeft K (Fin 1)) ≫ ·) hφA).trans ?_
      exact (SSet.comp_const _ _).trans
        ((congrArg (d ≫ ·) (fibre_ι_comp (commutativeModules.toAlgebras q) A)).trans
          (SSet.comp_const _ _)).symm
    · let k' := (nerveMap (Join.inclLeft K (Fin 1))).app n k
      have hk' : k' ∈ (rim K 0).obj n := ⟨0, fun i h ↦ by cases h⟩
      have hfk : f.app n ⟨k', hk'⟩ = d.app n k := by
        obtain ⟨y, hy, hfy⟩ := hf n ⟨k', hk'⟩
        obtain rfl : y = k := comp_inclLeft_injective hy
        exact hfy
      let p : (matchedPairs (chain γ) semiInertArrows.source : SSet.{u}).obj n :=
        ⟨(k', t), (ConcreteCategory.congr_hom (NatTrans.congr_app hφ n) k').symm.trans hx⟩
      have ht : (nerveMap (toArrows γ)).app n ((ofPairs γ).app n p) = t :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (ofPairs_toArrows γ) n) p
      have ht' := congrArg (semiInertArrows.source.app n) ht
      refine (commutativeModules.value_congr rfl ht.symm _).trans
        ((hφG n ((ofPairs γ).app n p) (hx.trans ht'.symm)).trans
          ((hGrim n ((ofPairs γ).app n p) hk' ?_).trans
            (commutativeModules.value_congr (congrArg Subtype.val hfk) ht _)))
      exact (congrArg ((commutativeModules.toFinPointed q).app n)
        (congrArg Subtype.val hfk)).trans (hy.trans ht'.symm)
  · refine isColimitOver_of_values _ hφ fun b hb ↦ ?_
    rw [hval]
    exact hGc b hb
  · rw [← units_values _ hφ, hval]
    exact hcone (FinPtd.isSemiInert_id s)

end commutativeModulesOver

end InfinityCat
