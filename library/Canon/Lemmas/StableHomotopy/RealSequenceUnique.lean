import Canon.Lemmas.StableHomotopy.EquivariantFiberInvariance
import Canon.Lemmas.StableHomotopy.RealInclusionUnique

/-!
# The exponential sequence with real structures is unique

For a spectrum `J` that is `I_{ℤ(1)}` and every degree `d`, any two exponential sequences

  `Σᵈ⁻¹ I_{ℂˣ} → Σᵈ I_{ℤ(1)}^γ → Σᵈ Hℂ`

of spectra with real structures are isomorphic in the Borel homotopy category, over
`Σᵈ I_{ℤ(1)}^γ`. So the inclusion of `Σᵈ I_{ℤ(1)}^γ` is determined by its effect on homotopy
groups, and with it the real structure on `I_{ℂˣ}`.

## Main results

* `GSpectrum.exists_iso_fiber_comp`: isomorphic arrows have isomorphic homotopy fibres, compatibly
  with the projections.
* `GSpectrum.IsRealExponentialInclusion.exists_iso_comp`: the inclusion is unique.
* `GSpectrum.RealExponentialSequence.exists_iso`: the sequence is unique.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace SequentialSpectrum

/-- Every spectrum whose only homotopy group is isomorphic to `ℂ` and lies in degree `d` represents
the homomorphisms from `π_d` to `ℂ`. -/
def RepresentsCharactersIn (d : ℤ) : Prop :=
  ∀ (C : SequentialSpectrum.{0}) (θ : C.homotopyGroup d →* Multiplicative ℂ),
    Function.Bijective θ → (∀ k : ℤ, k ≠ d → Subsingleton (C.homotopyGroup k)) →
      ∀ B : SequentialSpectrum.{0}, Function.Bijective fun g : HomotopyClasses B C =>
        θ.comp ((hoHomotopyGroupCommGrp d).map g).hom

/-- The passage from one degree to the next, by loops. -/
theorem RepresentsCharactersIn.succ {d : ℤ} (ih : RepresentsCharactersIn d) :
    RepresentsCharactersIn (d + 1) := by
  intro C θ hθ hC B
  let e := loopMulEquiv C d
  have hk (k : ℤ) (hk : k ≠ d) : Subsingleton (C.loop.homotopyGroup k) :=
    (loopMulEquiv C k).symm.toEquiv.subsingleton_congr.2
      (hC (k + 1) fun h => hk (add_right_cancel h))
  have h := ih C.loop (θ.comp e.symm.toMonoidHom) (hθ.comp e.symm.bijective) hk B.loop
  have h' := h.comp (f := fun g : HomotopyClasses B C => hoLoop.map g)
    ⟨hoLoop.map_injective, hoLoop.map_surjective⟩
  let r : (B.loop.homotopyGroup d →* Multiplicative ℂ) ≃
      (B.homotopyGroup (d + 1) →* Multiplicative ℂ) :=
    { toFun := fun φ => φ.comp (loopMulEquiv B d).toMonoidHom
      invFun := fun φ => φ.comp (loopMulEquiv B d).symm.toMonoidHom
      left_inv := fun φ => MonoidHom.ext fun x =>
        congrArg φ ((loopMulEquiv B d).apply_symm_apply x)
      right_inv := fun φ => MonoidHom.ext fun x =>
        congrArg φ ((loopMulEquiv B d).symm_apply_apply x) }
  refine (congrArg Function.Bijective (funext fun g => MonoidHom.ext fun z => ?_)).mp
    (r.bijective.comp h')
  exact congrArg θ ((congrArg e.symm (loopMulEquiv_map d g z).symm).trans
    (e.symm_apply_apply _))

/-- Maps into a suspension of `Hℂ` are classified by their effect on its homotopy group. -/
theorem representsCharactersIn
    (hS : ∀ j : ℕ, 0 < j → IsMulTorsion (sphereSpectrum.{0}.homotopyGroup j)) (d : ℕ) :
    RepresentsCharactersIn d := by
  induction d with
  | zero => exact fun _ θ hθ hC =>
      FurtherNotions.CharacterDual.representsCharacters_of_isEilenbergMacLane hS ⟨hθ, hC⟩
  | succ d ih =>
    rw [Nat.cast_succ]
    exact ih.succ

end SequentialSpectrum

namespace GSpectrum

section Fiber

variable {G : Type u} [Group G] [TopologicalSpace G] {X Y X' Y' : GSpectrum.{u} G}

/-- A commutative square whose two sides are Borel weak equivalences gives an isomorphism of the
homotopy fibres, compatible with the projections. -/
theorem exists_iso_fiber_of_square {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') (ha : borelWeakEquivalences G a) (hb : borelWeakEquivalences G b) :
    ∃ e : (toBorelHomotopyCategory G).obj (fiber f) ≅ (toBorelHomotopyCategory G).obj (fiber f'),
      e.hom ≫ (toBorelHomotopyCategory G).map (fiberProjection f') =
        (toBorelHomotopyCategory G).map (fiberProjection f) ≫
          (toBorelHomotopyCategory G).map a := by
  refine ⟨Localization.isoOfHom (toBorelHomotopyCategory G) (borelWeakEquivalences G)
    (fiberMap a b h)
    (SequentialSpectrum.weakEquivalences_fiberMap a.hom b.hom (congrArg Hom.hom h) ha hb), ?_⟩
  have h' : fiberMap a b h ≫ fiberProjection f' = fiberProjection f ≫ a := rfl
  rw [← Functor.map_comp, ← h', Functor.map_comp]
  rfl

/-- Equivariantly homotopic maps have isomorphic homotopy fibres, compatibly with the
projections. -/
theorem exists_iso_fiber_of_homotopy (H : X ⟶ Y.pathSpectrum) {p₀ p₁ : X ⟶ Y}
    (h₀ : H ≫ Y.pathEval 0 = p₀) (h₁ : H ≫ Y.pathEval 1 = p₁) :
    ∃ e : (toBorelHomotopyCategory G).obj (fiber p₀) ≅ (toBorelHomotopyCategory G).obj (fiber p₁),
      e.hom ≫ (toBorelHomotopyCategory G).map (fiberProjection p₁) =
        (toBorelHomotopyCategory G).map (fiberProjection p₀) := by
  subst h₀ h₁
  have key (s : I) := exists_iso_fiber_of_square (f := H) (f' := H ≫ Y.pathEval s) (𝟙 X)
    (Y.pathEval s) (Category.id_comp _).symm ((borelWeakEquivalences G).id_mem X)
    (borelWeakEquivalences_pathEval Y s)
  obtain ⟨e₀, h₀⟩ := key 0
  obtain ⟨e₁, h₁⟩ := key 1
  refine ⟨e₀.symm ≪≫ e₁, ?_⟩
  rw [Iso.trans_hom, Category.assoc, h₁, ← h₀, Iso.symm_hom, e₀.inv_hom_id_assoc]

/-- Roofs with the same morphism in the homotopy category have second maps with isomorphic
homotopy fibres, compatibly with the maps to the source of the morphism. -/
theorem Roof.exists_iso_fiber_of_toHom_eq {R : GSpectrum.{u} G} {ρ ξ : Roof R Y}
    (h : ρ.toHom = ξ.toHom) :
    ∃ e : (toBorelHomotopyCategory G).obj (fiber ρ.fwd) ≅
        (toBorelHomotopyCategory G).obj (fiber ξ.fwd),
      e.hom ≫ (toBorelHomotopyCategory G).map (fiberProjection ξ.fwd ≫ ξ.back) =
        (toBorelHomotopyCategory G).map (fiberProjection ρ.fwd ≫ ρ.back) := by
  let Q := toBorelHomotopyCategory G
  refine (iff_of_toHom_eq (P := fun ρ' : Roof R Y => ∃ e : Q.obj (fiber ρ'.fwd) ≅
    Q.obj (fiber ξ.fwd), e.hom ≫ Q.map (fiberProjection ξ.fwd ≫ ξ.back) =
      Q.map (fiberProjection ρ'.fwd ≫ ρ'.back)) (fun ρ₁ ρ₂ hs => ?_) h).2
        ⟨Iso.refl _, Category.id_comp _⟩
  obtain ⟨e, he⟩ : ∃ e : Q.obj (fiber ρ₁.fwd) ≅ Q.obj (fiber ρ₂.fwd),
      e.hom ≫ Q.map (fiberProjection ρ₂.fwd ≫ ρ₂.back) =
        Q.map (fiberProjection ρ₁.fwd ≫ ρ₁.back) := by
    cases hs with
    | refine w hw p t ht =>
      obtain ⟨e, he⟩ := exists_iso_fiber_of_square (f := t ≫ p) (f' := p) t (𝟙 Y)
        (Category.comp_id _) ht ((borelWeakEquivalences G).id_mem Y)
      refine ⟨e.symm, ?_⟩
      rw [Iso.symm_hom, Iso.inv_comp_eq]
      simp only [Q, Functor.map_comp]
      rw [← Category.assoc, ← he, Category.assoc]
    | homotopy w hw H =>
      obtain ⟨e, he⟩ := exists_iso_fiber_of_homotopy H rfl rfl
      exact ⟨e, by simp only [Q, Functor.map_comp]; rw [← Category.assoc, he]⟩
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e.symm ≪≫ i, by
      rw [Iso.trans_hom, Category.assoc, hi, Iso.symm_hom, Iso.inv_comp_eq, he]⟩
  · rintro ⟨i, hi⟩
    exact ⟨e ≪≫ i, by rw [Iso.trans_hom, Category.assoc, hi, he]⟩

/-- The homotopy fibre is well defined on the homotopy category: equivariant maps that are
isomorphic as arrows of it have isomorphic homotopy fibres, compatibly with the projections. -/
theorem exists_iso_fiber_comp (f : X ⟶ Y) (f' : X' ⟶ Y')
    (a : (toBorelHomotopyCategory G).obj X ≅ (toBorelHomotopyCategory G).obj X')
    (b : (toBorelHomotopyCategory G).obj Y ≅ (toBorelHomotopyCategory G).obj Y')
    (h : (toBorelHomotopyCategory G).map f ≫ b.hom =
      a.hom ≫ (toBorelHomotopyCategory G).map f') :
    ∃ e : (toBorelHomotopyCategory G).obj (fiber f) ≅ (toBorelHomotopyCategory G).obj (fiber f'),
      e.hom ≫ (toBorelHomotopyCategory G).map (fiberProjection f') =
        (toBorelHomotopyCategory G).map (fiberProjection f) ≫ a.hom := by
  let Q := toBorelHomotopyCategory G
  obtain ⟨β, hβ⟩ := Roof.exists_toHom_eq b.hom
  obtain ⟨α, hα⟩ := Roof.exists_toHom_eq a.hom
  have : IsIso β.toHom := hβ ▸ inferInstance
  have : IsIso α.toHom := hα ▸ inferInstance
  -- the roof of `f` followed by `b`, through the homotopy pullback of `f` along the roof of `b`
  have hs := borelWeakEquivalences_homotopyPullbackSnd β.back f β.back_mem
  let ρ₁ : Roof X Y' := ⟨homotopyPullback β.back f, homotopyPullbackSnd β.back f, hs,
    homotopyPullbackFst β.back f ≫ β.fwd⟩
  have hρ₁ : ρ₁.toHom = Q.map f ≫ b.hom := by
    refine (Roof.toHom_eq_iff ρ₁ _).2 ?_
    have h0 := congrArg Q.map (homotopyPullbackPath_pathEval_zero β.back f)
    have h1 := congrArg Q.map (homotopyPullbackPath_pathEval_one β.back f)
    rw [Functor.map_comp] at h0 h1
    rw [Y.map_pathEval_eq _ (borelWeakEquivalences G).Q_inverts 0 1, h1] at h0
    show Q.map (homotopyPullbackFst β.back f ≫ β.fwd) =
      Q.map (homotopyPullbackSnd β.back f) ≫ Q.map f ≫ b.hom
    rw [← Category.assoc, ← Functor.map_comp, h0, Functor.map_comp, Functor.map_comp,
      Category.assoc, ← hβ, Roof.map_back_comp_toHom]
  have post {A B B' : GSpectrum.{u} G} (p : A ⟶ B) (v : B ⟶ B')
      (hv : borelWeakEquivalences G v) := exists_iso_fiber_of_square (f := p) (f' := p ≫ v) (𝟙 A) v
    (Category.id_comp _).symm ((borelWeakEquivalences G).id_mem A) hv
  have pre {A A' B : GSpectrum.{u} G} (t : A' ⟶ A) (ht : borelWeakEquivalences G t) (p : A ⟶ B) :=
    exists_iso_fiber_of_square (f := t ≫ p) (f' := p) t (𝟙 B) (Category.comp_id _) ht
      ((borelWeakEquivalences G).id_mem B)
  -- the homotopy fibre of the second map of this roof is that of `f`
  obtain ⟨i₁, h₁⟩ := post (homotopyPullbackFst β.back f) β.fwd β.borelWeakEquivalences_fwd
  obtain ⟨i₂, h₂⟩ := post (homotopyPullbackFst β.back f) β.back β.back_mem
  obtain ⟨i₃, h₃⟩ := exists_iso_fiber_of_homotopy (homotopyPullbackPath β.back f)
    (homotopyPullbackPath_pathEval_zero β.back f) (homotopyPullbackPath_pathEval_one β.back f)
  obtain ⟨i₄, h₄⟩ := pre (homotopyPullbackSnd β.back f) hs f
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h₁ h₂
  -- the roof of `a` followed by `f'`
  have hρ₂ : (α.comp f').toHom = a.hom ≫ Q.map f' := by rw [← Roof.toHom_comp_map, hα]
  obtain ⟨e₂, he₂⟩ := pre α.fwd α.borelWeakEquivalences_fwd f'
  obtain ⟨e, he⟩ := Roof.exists_iso_fiber_of_toHom_eq (hρ₁.trans (h.trans hρ₂.symm))
  obtain ⟨e', he'⟩ : ∃ e' : Q.obj (fiber ρ₁.fwd) ≅ Q.obj (fiber f'), e'.hom ≫
      Q.map (fiberProjection f') = Q.map (fiberProjection ρ₁.fwd) ≫ Q.map ρ₁.back ≫ a.hom := by
    refine ⟨e.trans e₂, ?_⟩
    have h5 : Q.map α.fwd = Q.map α.back ≫ a.hom := by rw [← hα, Roof.map_back_comp_toHom]
    refine (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) he₂).trans ?_)
    have he := he.trans (Q.map_comp _ _)
    have h6 := (congrArg (e.hom ≫ ·)
      (Q.map_comp (fiberProjection (α.fwd ≫ f')) α.back)).symm.trans he
    rw [h5]
    refine Eq.trans ?_ ((congrArg (· ≫ a.hom) h6).trans (Category.assoc _ _ _))
    exact (congrArg (e.hom ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  refine ⟨i₄.symm ≪≫ i₃.symm ≪≫ i₂.symm ≪≫ i₁ ≪≫ e', ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [he', Iso.inv_comp_eq, Iso.inv_comp_eq, Iso.inv_comp_eq]
  rw [reassoc_of% h₄, reassoc_of% h₃, reassoc_of% h₂]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Q.map ρ₁.back ≫ a.hom) h₁)

end Fiber

variable {J : SequentialSpectrum.{0}} {d : ℕ}

/-- The inclusion of `Σᵈ I_{ℤ(1)}^γ` in `Σᵈ Hℂ` is unique up to an isomorphism of the target. -/
theorem IsRealExponentialInclusion.exists_iso_comp {C C' : GSpectrum.{0} ℤˣ}
    {i : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ C}
    {i' : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ C'}
    (h : IsRealExponentialInclusion J d i) (h' : IsRealExponentialInclusion J d i') :
    ∃ b : (toBorelHomotopyCategory ℤˣ).obj C ≅ (toBorelHomotopyCategory ℤˣ).obj C',
      (toBorelHomotopyCategory ℤˣ).map i ≫ b.hom = (toBorelHomotopyCategory ℤˣ).map i' := by
  let P := SequentialSpectrum.toHomotopyCategory.{0}
  let Q := toBorelHomotopyCategory ℤˣ
  let F := SequentialSpectrum.hoHomotopyGroupCommGrp.{0} d
  have hdiv := h'.bijective_pow 2 two_pos
  obtain ⟨hJ, hC, ι, hι, hconj, hinj, hr⟩ := h
  obtain ⟨-, hC', ι', hι', hconj', -, hr'⟩ := h'
  have hS := fun j (hj : 0 < j) => FurtherNotions.CharacterDual.isMulTorsion_of_isAndersonDual hJ hj
  have hR := SequentialSpectrum.representsCharactersIn hS d _ ι hι hC
  have hR' := SequentialSpectrum.representsCharactersIn hS d _ ι' hι' hC'
  -- the two identifications of the source in degree `d` with `ℤ(1)` differ by a sign
  obtain ⟨m, hm, hχ⟩ := Complex.exists_eq_zpow_of_range_eq
    (χ := ι.comp (SequentialSpectrum.Hom.homotopyGroupMap i.hom d))
    (χ' := ι'.comp (SequentialSpectrum.Hom.homotopyGroupMap i'.hom d)) (hι.1.comp hinj) hr hr'
  have hmm : m * m = 1 := by rcases hm with rfl | rfl <;> rfl
  -- the isomorphism of `Hℂ` that extends it
  obtain ⟨b, hb⟩ := (hR' C.toSequentialSpectrum).2 ((zpowGroupHom m).comp ι)
  obtain ⟨c, hc⟩ := (hR C'.toSequentialSpectrum).2 ((zpowGroupHom m).comp ι')
  replace hb (z) : ι' ((F.map b).hom z) = ι z ^ m := DFunLike.congr_fun hb z
  replace hc (z) : ι ((F.map c).hom z) = ι' z ^ m := DFunLike.congr_fun hc z
  have hcomp {A B D : SequentialSpectrum.{0}} (p : SequentialSpectrum.HomotopyClasses A B)
      (q : SequentialSpectrum.HomotopyClasses B D) (z : A.homotopyGroup d) :
      (F.map (p ≫ q)).hom z = (F.map q).hom ((F.map p).hom z) :=
    SequentialSpectrum.map_comp_hom_apply (F := F) p q z
  have hbc : b ≫ c = 𝟙 _ := (hR _).1 (MonoidHom.ext fun z => by
    refine (congrArg ι (hcomp b c z)).trans ((hc _).trans ?_)
    rw [hb, ← zpow_mul, hmm, zpow_one]
    exact congrArg ι (congrArg (fun g => CommGrpCat.Hom.hom g z) (F.map_id (P.obj _)).symm))
  have hcb : c ≫ b = 𝟙 _ := (hR' _).1 (MonoidHom.ext fun z => by
    refine (congrArg ι' (hcomp c b z)).trans ((hb _).trans ?_)
    rw [hc, ← zpow_mul, hmm, zpow_one]
    exact congrArg ι' (congrArg (fun g => CommGrpCat.Hom.hom g z) (F.map_id (P.obj _)).symm))
  have hbi : IsIso b := ⟨c, hbc, hcb⟩
  have hσ : P.map (C.actMap (-1)) ≫ b = b ≫ P.map (C'.actMap (-1)) := by
    refine (hR' _).1 (MonoidHom.ext fun z => Multiplicative.toAdd.injective ?_)
    refine (congrArg (fun w => Multiplicative.toAdd (ι' w))
      (hcomp (P.map (C.actMap (-1))) b z)).trans (Eq.trans ?_
        (congrArg (fun w => Multiplicative.toAdd (ι' w))
          (hcomp b (P.map (C'.actMap (-1))) z)).symm)
    refine (congrArg Multiplicative.toAdd (hb _)).trans (Eq.trans ?_ (hconj' _).symm)
    refine (toAdd_zpow _ _).trans ((congrArg (m • ·) (hconj z)).trans ?_)
    refine (map_zsmul (starRingEnd ℂ) _ _).symm.trans (congrArg _ ?_)
    exact (toAdd_zpow _ _).symm.trans (congrArg Multiplicative.toAdd (hb z).symm)
  obtain ⟨φ, hφ⟩ := exists_hoForget_map_eq hdiv b hσ
  have : IsIso (hoForget.map φ) := hφ ▸ hbi
  have : IsIso φ := isIso_of_isIso_hoForget_map φ
  refine ⟨asIso φ, sub_eq_zero.1 (eq_zero_of_hoForget_map_eq_zero hdiv (hoForget.map_sub.trans
    (sub_eq_zero.2 ((hR' _).1 (MonoidHom.ext fun z => ?_)))))⟩
  refine (congrArg ι' (hoForget_map_comp_apply (Q.map i) φ d z)).trans (Eq.trans ?_ (hχ z).symm)
  exact (congrArg (fun g : SequentialSpectrum.HomotopyClasses _ _ => ι' ((F.map g).hom _)) hφ).trans
    (hb _)

/-- Two real exponential sequences of one spectrum in one degree are isomorphic over
`Σᵈ I_{ℤ(1)}^γ`. -/
theorem RealExponentialSequence.exists_iso (E E' : RealExponentialSequence J d) :
    ∃ (a : (toBorelHomotopyCategory ℤˣ).obj E.unitsDual ≅
        (toBorelHomotopyCategory ℤˣ).obj E'.unitsDual)
      (b : (toBorelHomotopyCategory ℤˣ).obj E.realComplex ≅
        (toBorelHomotopyCategory ℤˣ).obj E'.realComplex),
      a.hom ≫ E'.toContinuous = E.toContinuous ∧
        (toBorelHomotopyCategory ℤˣ).map E.inclusion ≫ b.hom =
          (toBorelHomotopyCategory ℤˣ).map E'.inclusion := by
  obtain ⟨b, hb⟩ := E.isRealExponentialInclusion.exists_iso_comp E'.isRealExponentialInclusion
  obtain ⟨e, he⟩ := exists_iso_fiber_comp E.inclusion E'.inclusion (Iso.refl _) b
    (hb.trans (Category.id_comp _).symm)
  obtain ⟨u, hu⟩ := E.exists_iso_fiber
  obtain ⟨u', hu'⟩ := E'.exists_iso_fiber
  refine ⟨u ≪≫ e ≪≫ u'.symm, b, ?_, hb⟩
  rw [hu, hu', Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Iso.symm_hom,
    u'.inv_hom_id_assoc, he, Iso.refl_hom, Category.comp_id]

end GSpectrum
