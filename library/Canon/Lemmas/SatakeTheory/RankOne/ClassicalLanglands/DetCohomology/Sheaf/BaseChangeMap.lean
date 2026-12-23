import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.PullbackSection
import Canon.Lemmas.ClassicalLanglands.SquareRoot.LocallyBijective
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DetCohomology.Sheaf.Invertible

/-!
# The base change isomorphism of determinants of cohomology

If resolutions exist near every point and pull back to resolutions, the pullbacks of sections
give the base change map of `D(E)`. It is the only one and is an isomorphism: it sends the
generator of a resolution to the generator of the pulled back resolution.

## Main statements

* `AlgebraicGeometry.DetCohomology.existsUnique_isDetBaseChange`.
* `AlgebraicGeometry.DetCohomology.isIso_of_isDetBaseChange`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace SatakeTheory.RankOne.AlgebraicGeometry.DetCohomology

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.DetCohomology
open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E : (DetCohomology.Total f S).Modules}
  (hE : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V))

variable (φ : S' ⟶ S)
  (hp : ∀ (V : S.left.affineOpens) (a : Resolution E V) (V' : S'.left.affineOpens)
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso)

/-- The pullback of a section of the determinant line. -/
def pullbackSections {U : S.left.Opens} (ω : sections E U) :
    sections ((Scheme.Modules.pullback (totalMap f φ)).obj E) (φ.left ⁻¹ᵁ U) :=
  (existsUnique_isPullbackSection φ hp ω hE).choose

/-- The pullback of a section is a pullback. -/
theorem isPullbackSection_pullbackSections {U : S.left.Opens} (ω : sections E U) :
    IsPullbackSection φ ω (pullbackSections hE φ hp ω) :=
  (existsUnique_isPullbackSection φ hp ω hE).choose_spec.1

/-- A pullback of a section is the pullback. -/
theorem IsPullbackSection.eq_pullbackSections {U : S.left.Opens} {ω : sections E U}
    {η : sections ((Scheme.Modules.pullback (totalMap f φ)).obj E) (φ.left ⁻¹ᵁ U)}
    (h : IsPullbackSection φ ω η) : η = pullbackSections hE φ hp ω :=
  (existsUnique_isPullbackSection φ hp ω hE).choose_spec.2 _ h

/-- The map `D(E) → φ_* D(φ^*E)` of pullbacks of sections. -/
def toPushforward : detCohomology f S E ⟶ (Scheme.Modules.pushforward φ.left).obj
    (detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)) :=
  ⟨{ app := fun U => ModuleCat.ofHom (X := (detCohomology f S E).val.obj U)
      (Y := ((Scheme.Modules.pushforward φ.left).obj
        (detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E))).val.obj U)
      { toFun := fun ω => pullbackSections hE φ hp ω
        map_add' := fun ω ω' => (IsPullbackSection.eq_pullbackSections hE φ hp
          fun V hV V' h a b δ hd => by
            have e := isPullbackSection_pullbackSections hE φ hp ω V hV V' h a b δ hd
            have e' := isPullbackSection_pullbackSections hE φ hp ω' V hV V' h a b δ hd
            refine (congrArg₂ (· + ·) e e').trans ?_
            rw [← mul_add, ← map_add]
            rfl).symm
        map_smul' := fun r ω => by
          refine (IsPullbackSection.eq_pullbackSections hE φ hp
            (η := φ.left.app U.unop r • pullbackSections hE φ hp ω)
            fun V hV V' h a b δ hd => ?_).symm
          have e := isPullbackSection_pullbackSections hE φ hp ω V hV V' h a b δ hd
          rw [DetCohomology.smul_apply, e]
          refine (mul_left_comm _ _ _).trans (congrArg (δ * ·) ?_)
          refine Eq.trans ?_ (map_mul (φ.left.appLE V.1 V'.1 h).hom _ _).symm
          refine congrArg (· * _) ?_
          refine Eq.trans ?_
            (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE φ.left h (homOfLE hV).op) r).symm
          exact ConcreteCategory.congr_hom (show φ.left.app U.unop ≫ S'.left.presheaf.map
              (homOfLE (h.trans (φ.left.preimage_mono hV))).op =
            φ.left.appLE U.unop V'.1 (h.trans (φ.left.preimage_mono hV)) from rfl) r }
     naturality := fun {U U'} i => by
      ext ω
      exact (IsPullbackSection.eq_pullbackSections hE φ hp fun V hV V' h a b δ hd =>
        isPullbackSection_pullbackSections hE φ hp ω V (hV.trans i.unop.le) V' h a b δ hd).symm }⟩

/-- A map is a base change map exactly when it sends every section to its pullback. -/
theorem isDetBaseChange_iff
    (β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)) :
    IsDetBaseChange φ E β ↔
      (Scheme.Modules.pullbackPushforwardAdjunction φ.left).homEquiv _ _ β =
        toPushforward hE φ hp := by
  refine ⟨fun h => Scheme.Modules.hom_ext _ _ fun U => ?_,
    fun h U ω V hV V' hle a b δ hd => ?_⟩
  · ext ω
    exact IsPullbackSection.eq_pullbackSections hE φ hp (ω := ω) fun V hV V' hle a b δ hd =>
      h U ω V hV V' hle a b δ hd
  · rw [h]
    exact isPullbackSection_pullbackSections hE φ hp ω V hV V' hle a b δ hd

include hE hp

/-- The base change map exists and is unique. -/
theorem existsUnique_isDetBaseChange : ∃! β, IsDetBaseChange φ E β := by
  refine ⟨((Scheme.Modules.pullbackPushforwardAdjunction φ.left).homEquiv _ _).symm
    (toPushforward hE φ hp), (isDetBaseChange_iff hE φ hp _).2 (Equiv.apply_symm_apply _ _),
    fun β hβ => ?_⟩
  rw [← (isDetBaseChange_iff hE φ hp β).1 hβ, Equiv.symm_apply_apply]

/-- Base change maps are isomorphisms. -/
theorem isIso_of_isDetBaseChange
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)}
    (hβ : IsDetBaseChange φ E β) : IsIso β := by
  have := (isInvertible_detCohomology hE).isQuasicoherent
  refine Scheme.Modules.isIso_of_locally_bijective β fun x => ?_
  obtain ⟨W₀, W, hxW₀, -, -, hle, ⟨a⟩⟩ := exists_resolution_nhds_map φ (U := ⊤) hE ⊤
    (show x ∈ (⊤ : S'.left.Opens) from trivial) trivial
  let a' := a.pullback φ (hp W a) W₀ hle
  let g : Γ(detCohomology f S E, W.1) := generator a le_rfl
  let σ := fun (V : S'.left.Opens) (h : V ≤ W₀.1) =>
    Scheme.Modules.pullbackSectionHom φ.left (detCohomology f S E) (h.trans hle) g
  -- the map sends the pulled back generator to the generator
  have hσ : ∀ (V : S'.left.Opens) (h : V ≤ W₀.1), β.app V (σ V h) =
      (show Γ(detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E), V) from
        generator a' h) := by
    intro V h
    have nat := ConcreteCategory.congr_hom (β.mapPresheaf.naturality (homOfLE (h.trans hle)).op)
      (((Scheme.Modules.pullbackPushforwardAdjunction φ.left).unit.app _).app W.1 g)
    refine nat.trans (Subtype.ext (funext₂ fun p b => ?_))
    show value (U := φ.left ⁻¹ᵁ W.1) _ p.1 (p.2.trans (h.trans hle)) b = _
    have hle' : p.1.1 ≤ φ.left ⁻¹ᵁ W.1 := (p.2.trans h).trans hle
    have key := eq_transition_mul (hp W a p.1 hle') b.isQuasiIso_self
      fun δ hd => hβ W.1 g W le_rfl p.1 hle' a b δ hd
    refine key.trans ?_
    have e : (a'.restrict (p.2.trans h)) = a.pullback φ (hp W a) p.1 hle' := by
      simp only [a', Resolution.pullback, Resolution.restrict, Resolution.mk.injEq]
      exact Frame.pullback_restrict φ a.toFrame hle (p.2.trans h)
    show _ = transition (a'.restrict _).res b.res
    rw [e, show value g W le_rfl a = 1 from ?_, map_one, mul_one]
    · rfl
    · have := generator_apply_self a le_rfl (W' := W) le_rfl
      rwa [Resolution.restrict_self] at this
  refine ⟨W₀.1, hxW₀, fun V hV => ⟨?_, fun η => ?_⟩⟩
  swap
  · obtain ⟨r, hr⟩ := (bijective_smul_generator a' hV).2 (show sections _ V from η)
    refine ⟨r • σ V hV, ?_⟩
    exact (Scheme.Modules.Hom.app_smul β r _).trans ((congrArg (r • ·) (hσ V hV)).trans hr)
  -- injectivity: over an affine open the pullback is spanned by the pulled back generator
  let P := (Scheme.Modules.pullback φ.left).obj (detCohomology f S E)
  have hspan : ∀ (Q : S'.left.affineOpens) (h : Q.1 ≤ W₀.1) (z : Γ(P, Q.1)),
      ∃ r : Γ(S'.left, Q.1), z = r • σ Q.1 h := by
    intro Q h z
    have hz : z ∈ Submodule.span Γ(S'.left, Q.1)
      (Set.range (Scheme.Modules.pullbackSectionHom φ.left
        (detCohomology f S E) (h.trans hle))) := by
      rw [(Scheme.Modules.isBaseChangeMap_pullbackSection φ.left (detCohomology f S E) W.2 Q.2
        (h.trans hle)).span_range]
      trivial
    suffices z ∈ Submodule.span Γ(S'.left, Q.1) {σ Q.1 h} from
      (Submodule.mem_span_singleton.1 this).imp fun _ => Eq.symm
    refine Submodule.span_le.2 ?_ hz
    rintro _ ⟨m, rfl⟩
    obtain ⟨c, hc⟩ := (bijective_smul_generator a le_rfl).2 (show sections E W.1 from m)
    refine Submodule.mem_span_singleton.2 ⟨φ.left.appLE W.1 Q.1 (h.trans hle) c, ?_⟩
    exact (Scheme.Modules.pullbackSection_smul (detCohomology f S E) (h.trans hle) c g).symm.trans
      (congrArg _ hc)
  intro z z' hzz
  let F : TopCat.Sheaf Ab.{u} S'.left := ⟨P.presheaf, P.isSheaf⟩
  refine F.eq_of_locally_eq' (fun Q : {Q : S'.left.affineOpens // Q.1 ≤ V} => Q.1.1) V
    (fun Q => homOfLE Q.2) (fun y hy => ?_) z z' fun Q => ?_
  · obtain ⟨Q, hQ, hyQ, hQV⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens hy
    exact Opens.mem_iSup.2 ⟨⟨⟨Q, hQ⟩, hQV⟩, hyQ⟩
  obtain ⟨r, hr⟩ := hspan Q.1 (Q.2.trans hV) (P.res Q.2 z)
  obtain ⟨r', hr'⟩ := hspan Q.1 (Q.2.trans hV) (P.res Q.2 z')
  have e : β.app Q.1.1 (P.res Q.2 z) = β.app Q.1.1 (P.res Q.2 z') :=
    (Scheme.Modules.res_app β Q.2 z).symm.trans ((congrArg _ hzz).trans
      (Scheme.Modules.res_app β Q.2 z'))
  rw [hr, hr', Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, hσ Q.1.1 (Q.2.trans hV)]
    at e
  have := (bijective_smul_generator a' (Q.2.trans hV)).1 e
  show P.res Q.2 z = P.res Q.2 z'
  rw [hr, hr', this]

end SatakeTheory.RankOne.AlgebraicGeometry.DetCohomology
