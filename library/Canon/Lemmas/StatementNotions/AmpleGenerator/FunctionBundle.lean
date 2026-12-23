import Canon.Lemmas.StatementNotions.AmpleGenerator.AffineSpace
import Canon.Lemmas.StatementNotions.AmpleGenerator.Weight
import Canon.Lemmas.StatementNotions.ModuliSpace.ProjectiveSpace

/-!
# The bundle of functions of degree one

On the stack of tuples of functions, read up to units, the functions in the tuple are the sections
of a line bundle. It comes from `𝒪(1)` on projective space, the moduli space of the tuples without
common zeros.

## Main definitions

* `StatementNotions.ScaledFunction.functionBundle k n`: this line bundle.

## Main results

* `StatementNotions.ScaledFunction.nonempty_ofScheme_iso`: it comes from `𝒪(1)`.
* `StatementNotions.ScaledFunction.exists_iso_tensorPow`: its powers are all line bundles.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace StackModule

noncomputable section

namespace StatementNotions

open Scheme.Modules hiding pullback

/-- On a module that comes from a scheme, the units over an identity are one. -/
theorem HasCocycle.eq_one_of_iso {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}
    {L : StackModule π} {c : ∀ {a b : Y}, (a ⟶ b) → Γ((π.obj a).left, ⊤)} (h : HasCocycle L c)
    {X : Over B} {q : ∀ y, π.obj y ⟶ X} {hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a}
    {N : X.left.Modules} (i : ofScheme q hq N ≅ L) {a : Y} {s : a ⟶ a}
    (hs : (π.map s).left = 𝟙 _) : c s = 1 := by
  obtain ⟨e, he, hc⟩ := h
  refine (he a ⊤ le_rfl).1 ?_
  dsimp only
  rw [res_self, one_smul]
  exact (hc s).symm.trans (restrictSection_eq_self_of_iso i hs (e a))

section

variable {A : Type u} [CommRing A] {X S T : Scheme.{u}} {t : X ⟶ Spec (.of A)}
  {D : ProjectiveChartData t} {q : S ⟶ X} {a : D.index → Γ(S, ⊤)}

variable (D q a) in
/-- The multiples of the section `e` by the functions `a` are the inverse images of the generators
of `𝒪(1)`. -/
def IsTwistFraction (e : Γ((Scheme.Modules.pullback q).obj (D.twist 1), ⊤)) : Prop :=
  ∀ (i : D.index) (V : S.Opens) (hV : V ≤ q ⁻¹ᵁ D.chart i), restrictFunction V (a i) •
    ((Scheme.Modules.pullback q).obj (D.twist 1)).res le_top e =
      pullbackSectionHom q (D.twist 1) hV (D.twistGenerator 1 i)

/-- The inverse image of `𝒪(1)` along a map given by coordinates has a generator of this kind. -/
theorem HasCoordinates.exists_isGenerator (h : HasCoordinates D q a) :
    ∃ e, IsGenerator ((Scheme.Modules.pullback q).obj (D.twist 1)) e ∧
      IsTwistFraction D q a e := by
  have hcov : ⨆ i, q ⁻¹ᵁ D.chart i = ⊤ := by
    rw [← q.preimage_iSup, D.iSup_chart, q.preimage_top]
  let N := (Scheme.Modules.pullback q).obj (D.twist 1)
  let e : ∀ i, Γ(structureModule S, q ⁻¹ᵁ D.chart i) := fun i =>
    restrictFunction (q ⁻¹ᵁ D.chart i) (a i) • (structureModule S).res le_top (oneSection S)
  let e' : ∀ i, Γ(N, q ⁻¹ᵁ D.chart i) := fun i =>
    pullbackSectionHom q (D.twist 1) le_rfl (D.twistGenerator 1 i)
  have hrel : RelatedAlike e e' := fun i j x hx => by
    refine ⟨_, le_rfl, q.appLE (D.chart j) _ inf_le_right (D.ratio j i), hx, ?_, ?_⟩
    · rw [res_smul, res_smul, smul_smul, res_res, res_res]
      refine congrArg (· • _) ?_
      refine (map_restrictFunction _ _).trans ((h.appLE_ratio inf_le_right i).symm.trans ?_)
      exact congrArg (_ * ·) (map_restrictFunction _ _).symm
    · have hW : q ⁻¹ᵁ D.chart i ⊓ q ⁻¹ᵁ D.chart j ≤ q ⁻¹ᵁ (D.chart j ⊓ D.chart i) :=
        le_inf inf_le_right inf_le_left
      have h1 := congrArg (pullbackSectionHom q (D.twist 1) hW)
        (D.res_twistGenerator 1 (inf_le_left : D.chart j ⊓ D.chart i ≤ _) inf_le_right)
      rw [pullbackSection_smul, pullbackSection_res, pullbackSection_res, pow_one] at h1
      rw [res_pullbackSection, res_pullbackSection]
      refine h1.trans (congrArg (· • _) ?_)
      exact ConcreteCategory.congr_hom (q.map_appLE hW (homOfLE inf_le_left).op) _
  obtain ⟨φ, hφ, -⟩ := existsUnique_iso_of_generators hcov
    (fun i => ((isGenerator_oneSection S).res le_top).smul
      (isUnit_restrictFunction (h.preimage_chart i).le))
    (fun i => IsGenerator.pullbackSection q (isInvertible_twist D 1).isQuasicoherent
      fun _ h => D.bijective_smul_twistGenerator 1 h) hrel
  refine ⟨φ.hom.app ⊤ (oneSection S), isGenerator_app φ.hom (isGenerator_oneSection S),
    fun i V hV => ?_⟩
  have h1 := congrArg (N.res hV) (hφ i)
  have h2 : N.res le_top (φ.hom.app ⊤ (oneSection S)) =
      φ.hom.app V ((structureModule S).res le_top (oneSection S)) := res_app _ _ _
  rw [res_pullbackSection] at h1
  refine Eq.trans ?_ h1
  rw [h2, res_app, res_smul, res_res, ← Scheme.Modules.Hom.app_smul]
  exact congrArg (fun r => φ.hom.app V (r • _)) (map_restrictFunction hV _).symm

end

/-- A map takes the inverse image of a section to a multiple of another one if this holds for the
multiples by functions without common zeros. -/
theorem sectionMap_eq_smul {S T : Scheme.{u}} {f : T ⟶ S} {M : S.Modules} {M' : T.Modules}
    (φ : (Scheme.Modules.pullback f).obj M ⟶ M') {ι : Type*} {a : ι → Γ(S, ⊤)} {b : ι → Γ(T, ⊤)}
    {u : Γ(T, ⊤)ˣ} (hu : ∀ i, f.appTop (a i) = u * b i) {e : Γ(M, ⊤)} {e' : Γ(M', ⊤)}
    (h : ∀ x : T, ∃ (i : ι) (V : S.Opens) (W : T.Opens) (hW : W ≤ f ⁻¹ᵁ V), x ∈ W ∧
      W ≤ T.basicOpen (b i) ∧
        φ.app W (pullbackSectionHom f M hW (restrictFunction V (a i) • M.res le_top e)) =
          restrictFunction W (b i) • M'.res le_top e') :
    sectionMap f φ e = (u⁻¹).val • e' := by
  refine eq_of_nhds_res_eq fun x _ => ?_
  obtain ⟨i, V, W, hW, hx, hb, h1⟩ := h x
  refine ⟨W, le_top, hx, ?_⟩
  have hf : f.appLE V W hW (restrictFunction V (a i)) =
      restrictFunction W u.val * restrictFunction W (b i) := by
    rw [← map_mul, ← hu, ← map_restrictFunction hW, ← app_restrictFunction]
    rfl
  rw [pullbackSection_smul, Scheme.Modules.Hom.app_smul, hf, pullbackSection_res] at h1
  have hc : IsUnit (restrictFunction W u.val * restrictFunction W (b i)) :=
    (u.isUnit.map _).mul (isUnit_restrictFunction hb)
  refine hc.smul_left_cancel.1 ?_
  have h3 : M'.res le_top (sectionMap f φ e) =
      φ.app W (pullbackSectionHom f M (hW.trans (f.preimage_mono le_top)) e) :=
    (res_app φ _ _).trans (congrArg (φ.app W) (res_pullbackSection M _ le_top e))
  rw [h3, h1, res_smul, smul_smul]
  refine congrArg (· • _) ?_
  have h2 : restrictFunction W u.val * restrictFunction W (u⁻¹).val = 1 := by
    rw [← map_mul, u.mul_inv, map_one]
  exact (by rw [mul_right_comm, h2, one_mul] : restrictFunction W u.val * restrictFunction W (b i) *
    restrictFunction W (u⁻¹).val = restrictFunction W (b i)).symm

/-- The generators of the inverse images of `𝒪(1)` change by the inverse of the unit by which the
coordinates change. -/
theorem sectionMap_twist {A : Type u} [CommRing A] {X S T : Scheme.{u}} {t : X ⟶ Spec (.of A)}
    {D : ProjectiveChartData t} {q : S ⟶ X} {f : T ⟶ S} {p : T ⟶ X} (w : f ≫ q = p)
    {a : D.index → Γ(S, ⊤)} {b : D.index → Γ(T, ⊤)} (hb : HasCoordinates D p b) {u : Γ(T, ⊤)ˣ}
    (hu : ∀ i, f.appTop (a i) = u * b i) {e : Γ((Scheme.Modules.pullback q).obj (D.twist 1), ⊤)}
    {e' : Γ((Scheme.Modules.pullback p).obj (D.twist 1), ⊤)} (he : IsTwistFraction D q a e)
    (he' : IsTwistFraction D p b e') :
    sectionMap f (pullbackCompCongrIso w (D.twist 1)).hom e = (u⁻¹).val • e' := by
  refine sectionMap_eq_smul _ hu fun x => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (Opens.mem_top (p x)))
  obtain ⟨V, W, hV, hW, hU, hx⟩ : ∃ (V : S.Opens) (W : T.Opens), V ≤ q ⁻¹ᵁ D.chart i ∧
      W ≤ f ⁻¹ᵁ V ∧ W ≤ p ⁻¹ᵁ D.chart i ∧ x ∈ W :=
    ⟨_, p ⁻¹ᵁ D.chart i, le_rfl, by rw [← Scheme.Hom.comp_preimage, w], le_rfl, hi⟩
  refine ⟨i, V, W, hW, hx, hU.trans (hb.preimage_chart i).le, ?_⟩
  rw [he i V hV, he' i W hU]
  exact pullbackCompCongr_app_pullbackSection w (D.twist 1) hV hW hU _

/-- The inverse image of `𝒪(1)` on a stack with coordinates is given by the inverses of the units by
which the coordinates change. -/
theorem hasCocycle_ofScheme_twist {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}
    {X : Over B} {q : ∀ y, π.obj y ⟶ X} (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a)
    {A : Type u} [CommRing A] {t : X.left ⟶ Spec (.of A)} {D : ProjectiveChartData t}
    {z : ∀ y, D.index → Γ((π.obj y).left, ⊤)} (hz : ∀ y, HasCoordinates D (q y).left (z y))
    {c : ∀ {a b : Y}, (a ⟶ b) → Γ((π.obj a).left, ⊤)ˣ}
    (hc : ∀ {a b : Y} (f : a ⟶ b) i, (π.map f).left.appTop (z b i) = (c f).val * z a i) :
    HasCocycle (ofScheme q hq (D.twist 1)) fun f => (c f)⁻¹.val := by
  have := (isInvertible_twist D 1).isQuasicoherent
  rw [ofScheme_eq]
  choose e he hmul using fun y => (hz y).exists_isGenerator
  refine ⟨e, he, fun {a b} f => ?_⟩
  unfold restrictSection
  rw [ofQuasicoherent_map]
  exact sectionMap_twist _ (hz a) (hc f) (hmul b) (hmul a)

namespace ScaledFunction

variable (k : Type) [Field k] (n : ℕ)

variable {k n} in
/-- The inverse units have the cocycle property. -/
theorem inv_unit_comp {a b d : ScaledFunction k (Fin (n + 1))} (f : a ⟶ b) (g : b ⟶ d) :
    ((f ≫ g).unit⁻¹).val = f.map.left.appTop (g.unit⁻¹).val * (f.unit⁻¹).val :=
  congrArg Units.val (mul_inv (Units.map _ g.unit) f.unit)

/-- The line bundle whose sections are the functions of degree one. -/
def functionBundle : StackModule (toBase (k := k) (ι := Fin (n + 1))) :=
  ofCocycle (fun f => f.unit⁻¹) inv_unit_comp

theorem hasCocycle_functionBundle : HasCocycle (functionBundle k n) fun f => (f.unit⁻¹).val :=
  hasCocycle_ofCocycle (π := toBase (k := k) (ι := Fin (n + 1))) (fun f => f.unit⁻¹) inv_unit_comp

theorem isLineBundle_functionBundle : (functionBundle k n).IsLineBundle :=
  (hasCocycle_functionBundle k n).isLineBundle

/-- The functions in the tuple are sections. -/
theorem sections_functionBundle_ne_bot : ((functionBundle k n).tensorPow 1).sections ≠ ⊥ := by
  refine ((hasCocycle_functionBundle k n).tensorPow 1).sections_ne_bot (fun a => a.val 0)
    (fun {a b} f => ?_) (y := point 1) (one_ne_zero : (1 : Γ(Spec (CommRingCat.of k), ⊤)) ≠ 0)
  refine (congrArg₂ (· * ·) (f.pull_val 0) (pow_one (f.unit⁻¹).val)).trans ?_
  exact (mul_right_comm _ _ _).trans
    ((congrArg (· * a.val 0) f.unit.mul_inv).trans (one_mul _))

/-- **On the tuples without common zeros the bundle comes from `𝒪(1)` on projective space.** -/
theorem nonempty_ofScheme_iso : Nonempty (ofScheme (toProjectiveSpace k n).ι.app
    (toProjectiveSpace k n).w ((projectiveSpaceChartData n k).twist 1) ≅
      ((functionBundle k n).tensorPow 1).pullback (withoutCommonZeros k n).ι) := by
  have h := hasCocycle_ofScheme_twist (toProjectiveSpace k n).w
    (fun a => hasCoordinates_coordinateMap a) (c := fun f => f.hom.unit) (fun f => f.hom.pull_val)
  exact h.nonempty_iso
    ((((hasCocycle_functionBundle k n).tensorPow 1).congr fun _ => pow_one _).pullback _)

variable {k n}

/-- The tuples without common zeros form an open part of the stack. -/
theorem exists_opens_withoutCommonZeros (b : ScaledFunction k (Fin (n + 1))) :
    ∃ U : (toBase.obj b).left.Opens, ∀ {a} (f : a ⟶ b),
      withoutCommonZeros k n a ↔ (toBase.map f).left ⁻¹ᵁ U = ⊤ := by
  refine ⟨⨆ i, b.base.left.basicOpen (b.val i), fun {a} f => ?_⟩
  have h (i : Fin (n + 1)) : f.map.left ⁻¹ᵁ b.base.left.basicOpen (b.val i) =
      a.base.left.basicOpen (a.val i) := by
    rw [Scheme.preimage_basicOpen_top]
    refine (congrArg a.base.left.basicOpen (f.pull_val i)).trans ?_
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ f.unit.isUnit, top_inf_eq]
  rw [withoutCommonZeros, ← iSup_congr h, ← Scheme.Hom.preimage_iSup]
  rfl

/-- There are tuples without common zeros. -/
theorem exists_withoutCommonZeros :
    ∃ a, withoutCommonZeros k n a ∧ Nonempty (toBase.obj a).left := by
  refine ⟨point 1, top_unique (le_iSup_of_le 0 ?_), inferInstanceAs (Nonempty (Spec _))⟩
  exact (Scheme.basicOpen_of_isUnit _ isUnit_one).ge
/-- **Every line bundle on the stack is a power of the bundle or inverse to one.** -/
theorem exists_iso_tensorPow {L : StackModule (toBase (k := k) (ι := Fin (n + 1)))}
    (hL : L.IsLineBundle) : ∃ m : ℕ, Nonempty (L ≅ (functionBundle k n).tensorPow m) ∨ Nonempty
      (L.tensor ((functionBundle k n).tensorPow m) ≅ (functionBundle k n).tensorPow 0) := by
  have h := (hasCocycle_functionBundle k n).tensorPow
  obtain ⟨i, hi⟩ := exists_hasCocycle hL
  obtain ⟨m, rfl | rfl⟩ := i.eq_nat_or_neg
  · refine ⟨m, Or.inr (((hi.tensor (h m)).congr fun f => ?_).nonempty_iso (h 0))⟩
    have h1 : f.unit ^ (m : ℤ) * f.unit⁻¹ ^ m = f.unit⁻¹ ^ 0 := by simp
    exact congrArg Units.val h1
  · refine ⟨m, Or.inl ((hi.congr fun f => ?_).nonempty_iso (h m))⟩
    have h1 : f.unit ^ (-m : ℤ) = f.unit⁻¹ ^ m := by simp
    exact congrArg Units.val h1

variable (k n) in
/-- The positive powers of the coordinate of the multiplicative group are not constant. -/
theorem laurentVariable_pow_ne_one {ι : Type} {m : ℕ} (hm : m ≠ 0) :
    laurentVariable k ι ^ m ≠ 1 := fun h => by
  have h1 : algebraMap (Polynomial (MvPolynomial ι k)) (LaurentRing k ι) (Polynomial.X ^ m) =
      algebraMap _ _ 1 :=
    (map_pow _ _ _).trans ((congrArg Units.val h).trans (map_one _).symm)
  have h2 := IsLocalization.injective (LaurentRing k ι)
    (Submonoid.powers_le.2 (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)) h1
  exact hm (by simpa using congrArg Polynomial.natDegree h2)

/-- **On all tuples no positive power of the bundle comes from a scheme:** the units act on its
value at the zero tuple. -/
theorem isEmpty_ofScheme_iso {m : ℕ} (hm : m ≠ 0)
    (M : Cocone ((⊤ : ObjectProperty (ScaledFunction k (Fin (n + 1)))).ι ⋙ toBase))
    (N : M.pt.left.Modules) : IsEmpty (ofScheme M.ι.app M.w N ≅
      ((functionBundle k n).tensorPow m).pullback (⊤ : ObjectProperty _).ι) := by
  refine ⟨fun i => ?_⟩
  let B := (unitPair k (Fin (n + 1))).base
  let ψ : LaurentRing k (Fin (n + 1)) ≃+* Γ(B.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentRing k (Fin (n + 1))))).symm.commRingCatIsoToRingEquiv
  let t : Γ(B.left, ⊤)ˣ := Units.map ψ.toRingHom.toMonoidHom (laurentVariable k _)
  let z : (⊤ : ObjectProperty (ScaledFunction k (Fin (n + 1)))).FullSubcategory := ⟨⟨B, 0⟩, trivial⟩
  let s : z ⟶ z := ObjectProperty.homMk ⟨𝟙 B, t, fun _ => (map_zero _).trans (mul_zero _).symm⟩
  have h2 : (t⁻¹).val ^ m = 1 := (((hasCocycle_functionBundle k n).tensorPow m).pullback
    (⊤ : ObjectProperty (ScaledFunction k (Fin (n + 1)))).ι).eq_one_of_iso i (s := s) rfl
  have h3 : t⁻¹ ^ m = 1 := Units.ext h2
  rw [inv_pow, inv_eq_one] at h3
  exact laurentVariable_pow_ne_one k hm (Units.map_injective (f := ψ.toRingHom.toMonoidHom)
    ψ.injective ((map_pow _ _ m).trans (h3.trans (map_one _).symm)))

end ScaledFunction

end StatementNotions
