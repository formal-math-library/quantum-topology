import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OfCocycle
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.FrameBundle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.LineFrames

/-!
# Torsors of the multiplicative group from invertible modules

A section of a torsor over an open turns the sections of its line into functions, bijectively.
Every invertible module is the line of the torsor glued from its changes of generators.

## Main results

* `AlgebraicGeometry.SchemeTorsor.existsUnique_lineValue_section`: sections of the line from
  their values along a section of the torsor.
* `AlgebraicGeometry.SchemeTorsor.exists_characterLine_iso`: every invertible module is a line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor
open _root_.AlgebraicGeometry.Scheme.Modules (IsGenerator)

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}

/-- Functions of an open of the base on a smaller open as functions on its scheme. -/
theorem bijective_appLE_openι {V W : Y.left.Opens} (h : W ≤ V) :
    Function.Bijective ((openι V).left.appLE W ((openι V).left ⁻¹ᵁ W) le_rfl) := by
  have : IsIso ((openι V).left.app W) :=
    V.ι.isIso_app W (by rwa [Scheme.Opens.opensRange_ι])
  rw [← Scheme.Hom.app_eq_appLE]
  exact ConcreteCategory.bijective_of_isIso _

variable {P : SchemeTorsor (multiplicativeGroup k) Y} {V : Y.left.Opens}
  (σ : openOver V ⟶ P.tot) (hσ : σ ≫ P.proj = openι V)

include hσ in
/-- Values along a section as semilinear maps. -/
theorem lineValue_smul_section {W : Y.left.Opens}
    (h : (openι V).left ⁻¹ᵁ W ≤ (σ ≫ P.proj).left ⁻¹ᵁ W) (r : Γ(Y.left, W))
    (s : Γ(P.characterLine, W)) :
    lineValue σ h (r • s) = (openι V).left.appLE W _ le_rfl r * lineValue σ h s := by
  rw [lineValue_smul]
  simp only [hσ]

include hσ in
/-- **Values along a section are bijective.** -/
theorem existsUnique_lineValue_section {W : Y.left.Opens} (hW : W ≤ V)
    (w : Γ((openOver V).left, (openι V).left ⁻¹ᵁ W)) :
    ∃! s : Γ(P.characterLine, W), ∀ h, lineValue σ h s = w := by
  have hle : ∀ W' : Y.left.Opens,
      (openι V).left ⁻¹ᵁ W' ≤ (σ ≫ P.proj).left ⁻¹ᵁ W' := fun W' => by rw [hσ]
  have hmap : ∀ {W₁ W₂ : Y.left.Opens} (l : W₂ ≤ W₁) (s : Γ(P.characterLine, W₁)),
      lineValue σ (hle W₂) (P.characterLine.res l s) =
        (openOver V).left.presheaf.map (homOfLE ((openι V).left.preimage_mono l)).op
          (lineValue σ (hle W₁) s) := fun l s =>
    (lineValue_map σ (hle _) l s).trans
      (map_lineValue σ (hle _) ((openι V).left.preimage_mono l) s).symm
  obtain ⟨U, t, hU, hy, ht⟩ := exists_generators P
  -- on an open inside the domain of a generator
  have hloc : ∀ (y : Y.left) (W' : Y.left.Opens), W' ≤ W → W' ≤ U y →
      Function.Bijective fun s : Γ(P.characterLine, W') => lineValue σ (hle W') s := by
    intro y W' hW' hyW
    have hb := bijective_appLE_openι (hW'.trans hW)
    have hu := P.isUnit_lineValue ((ht y).res hyW) σ (hle W')
    refine ⟨fun s s' h => ?_, fun z => ?_⟩
    · obtain ⟨r, rfl⟩ := (ht y W' hyW).2 s
      obtain ⟨r', rfl⟩ := (ht y W' hyW).2 s'
      dsimp only at h
      rw [lineValue_smul_section σ hσ, lineValue_smul_section σ hσ] at h
      exact congrArg (· • _) (hb.1 (hu.mul_right_cancel h))
    · obtain ⟨r, hr⟩ := hb.2 (z * (hu.unit⁻¹ :))
      refine ⟨r • P.characterLine.res hyW (t y), ?_⟩
      dsimp only
      rw [lineValue_smul_section σ hσ, hr, mul_assoc, hu.val_inv_mul, mul_one]
  let N : TopCat.Sheaf Ab.{u} Y.left.toTopCat :=
    ⟨P.characterLine.presheaf, P.characterLine.isSheaf⟩
  have hcov : W ≤ ⨆ y, W ⊓ U y := fun x hx => Opens.mem_iSup.2 ⟨x, hx, hy x⟩
  choose s₀ hs₀ using fun y => (hloc y (W ⊓ U y) inf_le_left inf_le_right).2
    ((openOver V).left.presheaf.map
      (homOfLE ((openι V).left.preimage_mono inf_le_left)).op w)
  obtain ⟨s, hs, -⟩ := N.existsUnique_gluing' (fun y => W ⊓ U y) W (fun _ => homOfLE inf_le_left)
    hcov s₀ fun i j => by
      refine (hloc i _ (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)).1 ?_
      refine (hmap inf_le_left (s₀ i)).trans (Eq.trans ?_ (hmap inf_le_right (s₀ j)).symm)
      dsimp only at hs₀
      rw [hs₀, hs₀, ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl
  have hsv : lineValue σ (hle W) s = w := by
    refine (openOver V).left.sheaf.eq_of_locally_eq' (fun y => (openι V).left ⁻¹ᵁ (W ⊓ U y))
      _ (fun y => homOfLE ((openι V).left.preimage_mono inf_le_left))
      (fun z hz => Opens.mem_iSup.2 ⟨(openι V).left z, hz, hy _⟩) _ _ fun y => ?_
    refine (hmap inf_le_left s).symm.trans ?_
    exact (congrArg (lineValue σ (hle _)) (hs y)).trans (hs₀ y)
  refine ⟨s, fun _ => hsv, fun s' hs' => ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' N (fun y => W ⊓ U y) W (fun _ => homOfLE inf_le_left)
    hcov s' s fun y => (hloc y _ inf_le_left inf_le_right).1 ?_
  refine (hmap inf_le_left s').trans (Eq.trans ?_ (hmap inf_le_left s).symm)
  rw [hs', hsv]

include hσ in
/-- **The section with value `1` along a section of the torsor is a generator.** -/
theorem isGenerator_of_lineValue_eq_one {s : Γ(P.characterLine, V)}
    (hs : ∀ h, lineValue σ (W := (openι V).left ⁻¹ᵁ V) h s = 1) :
    IsGenerator P.characterLine s := by
  intro W hW
  have h : (openι V).left ⁻¹ᵁ W ≤ (σ ≫ P.proj).left ⁻¹ᵁ W := by rw [hσ]
  have hres : lineValue σ h (P.characterLine.res hW s) = 1 := by
    refine (lineValue_map σ h hW s).trans ?_
    refine ((map_lineValue σ (by rw [hσ]) ((openι V).left.preimage_mono hW) s).symm).trans ?_
    rw [hs, map_one]
  have hb := bijective_appLE_openι (Y := Y) hW
  refine ⟨fun r r' e => hb.1 ?_, fun t => ?_⟩
  · have e' := congrArg (lineValue σ h) e
    dsimp only at e'
    rwa [lineValue_smul_section σ hσ, lineValue_smul_section σ hσ, hres, mul_one, mul_one] at e'
  · obtain ⟨r, hr⟩ := hb.2 (lineValue σ h t)
    refine ⟨r, (existsUnique_lineValue_section σ hσ hW (lineValue σ h t)).unique
      (fun h' => ?_) fun _ => rfl⟩
    rw [lineValue_smul_section σ hσ, hres, mul_one, hr]

/-- A choice of generators on the opens that have one changes by invertible functions forming a
cocycle. -/
theorem exists_generatorTransition {N : Y.left.Modules} {S : Y.left.Opens → Prop}
    (hS : ∀ V' V, V' ≤ V → S V → S V') (e : ∀ {V}, S V → Γ(N, V))
    (he : ∀ {V} (hV : S V), IsGenerator N (e hV)) :
    ∃ A : ∀ {V' V : Y.left.Opens}, V' ≤ V → S V → Γ(Y.left, V')ˣ,
      (∀ {V' V : Y.left.Opens} (h : V' ≤ V) (hV : S V),
        e (hS _ _ h hV) = (A h hV : Γ(Y.left, V')) • N.res h (e hV)) ∧
      ∀ {V'' V' V : Y.left.Opens} (h' : V'' ≤ V') (h : V' ≤ V) (hV : S V),
        (A (h'.trans h) hV : Γ(Y.left, V'')) =
          Y.left.presheaf.map (homOfLE h').op (A h hV : Γ(Y.left, V')) *
            A h' (hS _ _ h hV) := by
  have exU : ∀ {V' V : Y.left.Opens} (h : V' ≤ V) (hV : S V),
      ∃ a : Γ(Y.left, V')ˣ, e (hS _ _ h hV) = (a : Γ(Y.left, V')) • N.res h (e hV) := by
    intro V' V h hV
    obtain ⟨a, ha⟩ := (he hV V' h).2 (e (hS _ _ h hV))
    obtain ⟨b, hb⟩ := (he (hS _ _ h hV) V' le_rfl).2 (N.res h (e hV))
    dsimp only at ha hb
    rw [Scheme.Modules.res_self, ← ha, ← mul_smul] at hb
    exact ⟨Units.mkOfMulEqOne a b ((mul_comm a b).trans
      ((he hV V' h).1 (hb.trans (one_smul _ _).symm))), ha.symm⟩
  refine ⟨fun h hV => (exU h hV).choose, fun h hV => (exU h hV).choose_spec,
    fun {V'' V' V} h' h hV => (he hV V'' (h'.trans h)).1 ?_⟩
  dsimp only
  rw [← (exU (h'.trans h) hV).choose_spec]
  refine ((exU h' (hS _ _ h hV)).choose_spec).trans ?_
  refine (congrArg (fun z => _ • N.res h' z) ((exU h hV).choose_spec)).trans ?_
  rw [Scheme.Modules.res_smul, Scheme.Modules.res_res, ← mul_smul, mul_comm]

/-- Invertible functions forming a cocycle glue a torsor with sections changing by them. -/
theorem exists_torsor_of_units {S : Y.left.Opens → Prop} (hS : ∀ V' V, V' ≤ V → S V → S V')
    (hcov : ∀ x : Y.left, ∃ V, x ∈ V ∧ S V)
    (A : ∀ {V' V : Y.left.Opens}, V' ≤ V → S V → Γ(Y.left, V')ˣ)
    (hA : ∀ {V'' V' V : Y.left.Opens} (h' : V'' ≤ V') (h : V' ≤ V) (hV : S V),
      (A (h'.trans h) hV : Γ(Y.left, V'')) =
        Y.left.presheaf.map (homOfLE h').op (A h hV : Γ(Y.left, V')) * A h' (hS _ _ h hV)) :
    ∃ (F : SchemeTorsor (multiplicativeGroup k) Y)
      (σ : ∀ {V : Y.left.Opens}, S V → (openOver V ⟶ F.tot)),
      (∀ {V} (hV : S V), σ hV ≫ F.proj = openι V) ∧
      ∀ {V' V : Y.left.Opens} (h : V' ≤ V) (hV : S V),
        ∃ g : openOver V' ⟶ multiplicativeGroup k,
          MultiplicativePoint.coordinate g =
            (openι V').left.appLE V' ⊤ (Scheme.Opens.ι_preimage_self V').ge
              (A h hV : Γ(Y.left, V')) ∧
          lift (openIncl h ≫ σ hV) g ≫ F.act = σ (hS _ _ h hV) := by
  have exc : ∀ {V' V : Y.left.Opens} (h : V' ≤ V) (hV : S V),
      ∃ g : openOver V' ⟶ multiplicativeGroup k, MultiplicativePoint.coordinate g =
        (openι V').left.appLE V' ⊤ (Scheme.Opens.ι_preimage_self V').ge
          (A h hV : Γ(Y.left, V')) := fun {V' V} h hV =>
    MultiplicativePoint.exists_coordinate_eq (Z := openOver V')
      (Units.map ((openι V').left.appLE V' ⊤
        (Scheme.Opens.ι_preimage_self V').ge).hom.toMonoidHom (A h hV))
  let c : ∀ {V' V : Y.left.Opens}, V' ≤ V → S V → (openOver V' ⟶ multiplicativeGroup k) :=
    fun h hV => (exc h hV).choose
  have hc := fun {V' V : Y.left.Opens} (h : V' ≤ V) (hV : S V) => (exc h hV).choose_spec
  have hcc : ∀ {V'' V' V : Y.left.Opens} (h' : V'' ≤ V') (h : V' ≤ V) (hV : S V),
      c (h'.trans h) hV = (openIncl h' ≫ c h hV) * c h' (hS _ _ h hV) := by
    intro V'' V' V h' h hV
    refine MultiplicativePoint.coordinate_injective ?_
    rw [MultiplicativePoint.coordinate_mul, MultiplicativePoint.coordinate_comp, hc, hc, hc,
      hA h' h hV, map_mul]
    refine congrArg (· * _) ?_
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    refine (ConcreteCategory.congr_hom
      (Scheme.Hom.map_appLE _ _ (homOfLE h').op) _).trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE (openIncl h').left (openι V').left V' ⊤ ⊤ _ le_rfl) _).symm)
    simp only [show (openIncl h').left ≫ (openι V').left = (openι V'').left from
      congrArg CommaMorphism.left (openIncl_ι h')]
    rfl
  obtain ⟨T, π, inst, hT, hflat, hsurj, hlfp, σ, hσ, hσc⟩ :=
    exists_torsor_of_cocycle S hS hcov c hcc
  exact ⟨{ tot := T
           proj := π
           action := GrpObj.RightAction.ofPoints RightActObj.act RightActObj.act_one
             RightActObj.act_mul
           act_proj := hT.w
           isPullback := hT
           flat := hflat
           surjective := hsurj
           locallyOfFinitePresentation := hlfp }, σ, hσ,
    fun h hV => ⟨c h hV, hc h hV, hσc h hV⟩⟩

/-- The sections with value `1` along two sections of a torsor change by the function by which
the sections of the torsor change. -/
theorem eq_smul_res_of_act {V' V : Y.left.Opens} (h : V' ≤ V) (σ' : openOver V' ⟶ P.tot)
    (hσ' : σ' ≫ P.proj = openι V') (σ : openOver V ⟶ P.tot) (hσ : σ ≫ P.proj = openι V)
    (g : openOver V' ⟶ multiplicativeGroup k) (a : Γ(Y.left, V'))
    (hg : MultiplicativePoint.coordinate g =
      (openι V').left.appLE V' ⊤ (Scheme.Opens.ι_preimage_self V').ge a)
    (hlift : lift (openIncl h ≫ σ) g ≫ P.act = σ')
    {s : Γ(P.characterLine, V)} {s' : Γ(P.characterLine, V')}
    (hs : ∀ h₁, lineValue σ (W := (openι V).left ⁻¹ᵁ V) h₁ s = 1)
    (hs' : ∀ h₁, lineValue σ' (W := (openι V').left ⁻¹ᵁ V') h₁ s' = 1) :
    s' = a • P.characterLine.res h s := by
  refine (existsUnique_lineValue_section σ' hσ' (le_refl V') 1).unique hs' fun h' => ?_
  rw [lineValue_smul_section σ' hσ']
  refine Eq.trans (congrArg (_ * ·) (lineValue_map _ h' h _)) ?_
  have hq : (openι V').left ⁻¹ᵁ V' ≤ ((openIncl h ≫ σ) ≫ P.proj).left ⁻¹ᵁ V := by
    rw [Category.assoc, hσ, openIncl_ι]
    exact (openι V').left.preimage_mono h
  have e := lineValue_act (openIncl h ≫ σ) g hq
    (by rw [act_comp_proj_left]; exact hq) s
  rw [lineValue_comp (openIncl h) σ (W := (openι V).left ⁻¹ᵁ V) (by rw [hσ])
      (fun x _ => (Scheme.Opens.ι_preimage_self V).ge (Set.mem_univ ((openIncl h).left x))),
    hs, map_one, lineValue_congr hlift, hg] at e
  refine Eq.trans (congrArg (· * _) ?_) ((mul_comm _ _).trans e)
  exact (ConcreteCategory.congr_hom ((openι V').left.appLE_map
    (U := V') (V := ⊤) (Scheme.Opens.ι_preimage_self V').ge
    (homOfLE (le_top : (openι V').left ⁻¹ᵁ V' ≤ ⊤)).op) a).symm

/-- **Every invertible module is the line of a torsor of the multiplicative group.** -/
theorem exists_characterLine_iso {N : Y.left.Modules} (hN : Scheme.Modules.IsInvertible N) :
    ∃ F : SchemeTorsor (multiplicativeGroup k) Y, Nonempty (F.characterLine ≅ N) := by
  classical
  let S : Y.left.Opens → Prop := fun V => ∃ e : Γ(N, V), IsGenerator N e
  have hS : ∀ V' V, V' ≤ V → S V → S V' := fun V' V h ⟨e, he⟩ => ⟨_, he.res h⟩
  have hcov : ∀ x : Y.left, ∃ V, x ∈ V ∧ S V := fun x => by
    obtain ⟨V, hx, e, he⟩ := hN.exists_isGenerator x
    exact ⟨V, hx, e, he⟩
  let e : ∀ {V}, S V → Γ(N, V) := fun hV => hV.choose
  have he : ∀ {V} (hV : S V), IsGenerator N (e hV) := fun hV => hV.choose_spec
  obtain ⟨A, hA, hA₂⟩ := exists_generatorTransition hS (fun {V} => @e V) (fun {V} => @he V)
  obtain ⟨F, σ, hσ, hσc⟩ := exists_torsor_of_units hS hcov A hA₂
  choose s hs _ using fun i : {V : Y.left.Opens // S V} =>
    existsUnique_lineValue_section (P := F) (σ i.2) (hσ i.2) (le_refl i.1) 1
  have hsgen : ∀ i, IsGenerator F.characterLine (s i) := fun i =>
    isGenerator_of_lineValue_eq_one (σ i.2) (hσ i.2) (hs i)
  have hchange : ∀ {V' V : Y.left.Opens} (h : V' ≤ V) (hV : S V),
      s ⟨V', hS _ _ h hV⟩ =
        (A h hV : Γ(Y.left, V')) • F.characterLine.res h (s ⟨V, hV⟩) := by
    intro V' V h hV
    obtain ⟨g, hg, hlift⟩ := hσc h hV
    exact eq_smul_res_of_act h _ (hσ _) _ (hσ _) g _ hg hlift (hs ⟨V, hV⟩) (hs ⟨V', _⟩)
  obtain ⟨φ, -⟩ := Scheme.Modules.exists_iso_of_trivializingSections
    (M := F.characterLine) (N := N) (U := fun i : {V : Y.left.Opens // S V} => i.1)
    (e := s) (f := fun i => e i.2)
    (fun x => ⟨⟨_, (hcov x).choose_spec.2⟩, (hcov x).choose_spec.1⟩)
    (fun i => hsgen i) (fun i => he i.2) fun i j => by
      let Aj := A (inf_le_right : i.1 ⊓ j.1 ≤ j.1) j.2
      let Ai := A (inf_le_left : i.1 ⊓ j.1 ≤ i.1) i.2
      refine ⟨(↑Aj⁻¹ : Γ(Y.left, i.1 ⊓ j.1)) * Ai, ?_, ?_⟩
      · have e₁ := (hchange (inf_le_left : i.1 ⊓ j.1 ≤ i.1) i.2).symm.trans
          (hchange (inf_le_right : i.1 ⊓ j.1 ≤ j.1) j.2)
        rw [mul_smul]
        refine Eq.trans ?_ (congrArg ((↑Aj⁻¹ : Γ(Y.left, i.1 ⊓ j.1)) • ·) e₁.symm)
        rw [← mul_smul, Units.inv_mul, one_smul]
      · have e₁ := (hA (inf_le_left : i.1 ⊓ j.1 ≤ i.1) i.2).symm.trans
          (hA (inf_le_right : i.1 ⊓ j.1 ≤ j.1) j.2)
        rw [mul_smul]
        refine Eq.trans ?_ (congrArg ((↑Aj⁻¹ : Γ(Y.left, i.1 ⊓ j.1)) • ·) e₁.symm)
        rw [← mul_smul, Units.inv_mul, one_smul]
  exact ⟨F, ⟨φ⟩⟩

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

end
