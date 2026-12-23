/-
Maps to the total space of a sum of tautological lines over the projective line.
-/
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Canon.StatementNotions.TautologicalSpace

/-!
# Maps to the total space of a sum of tautological lines

A morphism to the total space of `O(-1)^n` over a morphism `φ` to the projective line is a family
of sections of `φ^* O(-1)`.

## Main results

* `StatementNotions.GromovWitten.tautologicalSpace.existsUnique_hom`: the universal property.
* `StatementNotions.GromovWitten.tautologicalSpace.isPullback_chart`: the charts.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits GromovWitten
open ClassicalLanglands (restrictFun restrictFun_restrictFun restrictFun_self cocycleSections)

namespace StatementNotions.GromovWitten

variable (k : Type) [Field k] (n : Type)

namespace tautologicalSpace

/-- The charts of the total space. -/
def chart : ∀ i : Fin 2, 𝔸(n; standardChart k i) ⟶ (tautologicalSpace k n).left
  | 0 => pushout.inl (fibreInclusion k n) (fibreTransition k n)
  | 1 => pushout.inr (fibreInclusion k n) (fibreTransition k n)

instance (i : Fin 2) : IsOpenImmersion (chart k n i) := by
  fin_cases i
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span _ _) WalkingSpan.left))
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span _ _) WalkingSpan.right))

/-- The projection in a chart. -/
@[reassoc (attr := simp)]
theorem chart_hom (i : Fin 2) : chart k n i ≫ (tautologicalSpace k n).hom =
    𝔸(n; standardChart k i) ↘ standardChart k i ≫ (standardChart k i).ι := by
  fin_cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

/-- The charts agree over their common part. -/
theorem fibreInclusion_chart :
    fibreInclusion k n ≫ chart k n 0 = fibreTransition k n ≫ chart k n 1 :=
  pushout.condition

/-- The charts cover the total space. -/
theorem exists_chart_eq (x : (tautologicalSpace k n).left) : ∃ i, x ∈ Set.range (chart k n i) := by
  obtain ⟨i, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (span (fibreInclusion k n) (fibreTransition k n)) x
  rcases i with _ | _ | _
  · refine ⟨0, fibreInclusion k n y, ?_⟩
    exact (congrArg (fun m : 𝔸(n; chartOverlap k) ⟶
        pushout (fibreInclusion k n) (fibreTransition k n) => m y)
      (colimit.w (span (fibreInclusion k n) (fibreTransition k n)) WalkingSpan.Hom.fst) :)
  · exact ⟨0, y, rfl⟩
  · exact ⟨1, y, rfl⟩

/-- A point over the overlap in a trivial bundle comes from the overlap. -/
theorem exists_map_eq {S : Scheme.{0}} {U V : S.Opens} (h : U ≤ V) (y : 𝔸(n; V))
    (hy : ((𝔸(n; V) ↘ V) y).1 ∈ U) :
    ∃ z : 𝔸(n; U), AffineSpace.map n (S.homOfLE h) z = y := by
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
    (AffineSpace.isPullback_map (n := n) (S.homOfLE h)) y ⟨_, hy⟩ (Subtype.ext (by simp))
  exact ⟨z, hz⟩

/-- The projection of a point of a chart. -/
theorem chart_hom_apply (j : Fin 2) (y : 𝔸(n; standardChart k j)) :
    (tautologicalSpace k n).hom (chart k n j y) =
      ((𝔸(n; standardChart k j) ↘ standardChart k j) y).1 :=
  congrArg (fun m : 𝔸(n; standardChart k j) ⟶ (projectiveLine k).left => m y) (chart_hom k n j)

/-- A chart of the total space is the part over a chart of the line. -/
theorem preimage_standardChart (i : Fin 2) :
    (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i = (chart k n i).opensRange := by
  have e := chart_hom_apply k n
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨j, y, rfl⟩ := exists_chart_eq k n x
    have hy : ((𝔸(n; standardChart k j) ↘ standardChart k j) y).1 ∈ standardChart k i := e j y ▸ hx
    have hy' := ((𝔸(n; standardChart k j) ↘ standardChart k j) y).2
    fin_cases i <;> fin_cases j
    · exact ⟨y, rfl⟩
    · obtain ⟨z, rfl⟩ := exists_map_eq n (inf_le_right : chartOverlap k ≤ standardChart k 1) y
        ⟨hy, hy'⟩
      have := isIso_fibreScaling n (isUnit_overlapRatio k)
      obtain ⟨z, rfl⟩ := (fibreScaling n (overlapRatio k)).homeomorph.surjective z
      exact ⟨fibreInclusion k n z,
        congrArg (fun m : 𝔸(n; chartOverlap k) ⟶ _ => m z) (fibreInclusion_chart k n)⟩
    · obtain ⟨z, rfl⟩ := exists_map_eq n (inf_le_left : chartOverlap k ≤ standardChart k 0) y
        ⟨hy', hy⟩
      exact ⟨fibreTransition k n z,
        congrArg (fun m : 𝔸(n; chartOverlap k) ⟶ _ => m z) (fibreInclusion_chart k n).symm⟩
    · exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    show (tautologicalSpace k n).hom (chart k n i y) ∈ standardChart k i
    rw [e]
    exact ((𝔸(n; standardChart k i) ↘ standardChart k i) y).2

/-- **The total space is a trivial bundle over each chart of the line.** -/
theorem isPullback_chart (i : Fin 2) :
    IsPullback (𝔸(n; standardChart k i) ↘ standardChart k i) (chart k n i) (standardChart k i).ι
      (tautologicalSpace k n).hom :=
  IsOpenImmersion.isPullback _ _ _ _ (chart_hom k n i)
    (by rw [Scheme.Opens.opensRange_ι, preimage_standardChart])

/-- The functions on the image of an open immersion. -/
theorem bijective_appLE {A X : Scheme.{0}} (f : A ⟶ X) [IsOpenImmersion f] {W : X.Opens}
    (hW : W = f.opensRange) (h : ⊤ ≤ f ⁻¹ᵁ W) : Function.Bijective (f.appLE W ⊤ h) := by
  subst hW
  have := f.isIso_app f.opensRange le_rfl
  have e : f ⁻¹ᵁ f.opensRange = ⊤ := top_le_iff.1 h
  have : IsIso (f.appLE f.opensRange ⊤ h) := by
    rw [Scheme.Hom.appLE, show (homOfLE h).op = (eqToHom e.symm).op from rfl]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

/-- The charts lie over the charts of the line. -/
theorem top_le_preimage (i : Fin 2) :
    ⊤ ≤ chart k n i ⁻¹ᵁ (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i := by
  rw [preimage_standardChart]
  exact fun x _ => ⟨x, rfl⟩

/-- The fibre coordinates. -/
theorem existsUnique_fibreCoordinate (i : Fin 2) (l : n) :
    ∃! s : Γ((tautologicalSpace k n).left, (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i),
      (chart k n i).appLE _ ⊤ (top_le_preimage k n i) s = AffineSpace.coord _ l :=
  (bijective_appLE _ (preimage_standardChart k n i) _).existsUnique _

/-- The fibre coordinates. -/
def fibreCoordinate (i : Fin 2) (l : n) :
    Γ((tautologicalSpace k n).left, (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i) :=
  (existsUnique_fibreCoordinate k n i l).choose

/-- The fibre coordinates in a chart. -/
theorem chart_fibreCoordinate (i : Fin 2) (l : n) :
    (chart k n i).appLE _ ⊤ (top_le_preimage k n i) (fibreCoordinate k n i l) =
      AffineSpace.coord _ l :=
  (existsUnique_fibreCoordinate k n i l).choose_spec.1

/-- The overlap of the two charts of the total space. -/
theorem preimage_chartOverlap : (tautologicalSpace k n).hom ⁻¹ᵁ chartOverlap k =
    (fibreInclusion k n ≫ chart k n 0).opensRange := by
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ : x ∈ (chart k n 0).opensRange := preimage_standardChart k n 0 ▸ hx.1
    obtain ⟨z, rfl⟩ := exists_map_eq n (inf_le_left : chartOverlap k ≤ standardChart k 0) y
      (chart_hom_apply k n 0 y ▸ hx)
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨top_le_preimage k n 0 (x := fibreInclusion k n z) trivial,
      congrArg (fun m : 𝔸(n; chartOverlap k) ⟶ _ => m z) (fibreInclusion_chart k n) ▸
        top_le_preimage k n 1 (x := fibreTransition k n z) trivial⟩

/-- The pull back of a restriction. -/
theorem appLE_restrictFun {X Y : Scheme.{0}} (f : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) {W : X.Opens}
    (e : W ≤ f ⁻¹ᵁ V) (s : Γ(Y, U)) :
    f.appLE V W e (restrictFun h s) = f.appLE U W (e.trans (f.preimage_mono h)) s :=
  ConcreteCategory.congr_hom (f.map_appLE e (homOfLE h).op) s

/-- The restriction of a pull back. -/
theorem restrictFun_appLE {X Y : Scheme.{0}} (f : X ⟶ Y) {U : Y.Opens} {V W : X.Opens} (h : W ≤ V)
    (e : V ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    restrictFun h (f.appLE U V e s) = f.appLE U W (h.trans e) s :=
  ConcreteCategory.congr_hom (f.appLE_map e (homOfLE h).op) s

/-- The pull back by a composite. -/
theorem appLE_appLE {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) {q : X ⟶ Z} (hq : f ≫ g = q)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens} (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V)
    (e : W ≤ q ⁻¹ᵁ U) (s : Γ(Z, U)) : f.appLE V W e₂ (g.appLE U V e₁ s) = q.appLE U W e s := by
  subst hq
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE f g U V W e₁ e₂) s

/-- The change of the fibre coordinates. -/
theorem fibreTransition_appTop_coord (l : n) :
    (fibreTransition k n).appTop (AffineSpace.coord _ l) =
      (𝔸(n; chartOverlap k) ↘ chartOverlap k).appTop (overlapRatio k) * AffineSpace.coord _ l := by
  rw [fibreTransition, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
  exact AffineSpace.homOfVector_appTop_coord _ _ _

/-- The fibre coordinates change by the transition function of the tautological line. -/
theorem fibreCoordinate_one (l : n) {T : (tautologicalSpace k n).left.Opens}
    (h₀ : T ≤ (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k 0)
    (h₁ : T ≤ (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k 1) :
    restrictFun h₁ (fibreCoordinate k n 1 l) =
      restrictFun h₀ ((tautologicalSpace k n).hom.app (standardChart k 0) (coordinateRatio k 0 1)) *
        restrictFun h₀ (fibreCoordinate k n 0 l) := by
  have key : restrictFun ((tautologicalSpace k n).hom.preimage_mono inf_le_right)
        (fibreCoordinate k n 1 l) =
      restrictFun ((tautologicalSpace k n).hom.preimage_mono inf_le_left)
        ((tautologicalSpace k n).hom.app (standardChart k 0) (coordinateRatio k 0 1)) *
      restrictFun ((tautologicalSpace k n).hom.preimage_mono
        (inf_le_left : chartOverlap k ≤ standardChart k 0)) (fibreCoordinate k n 0 l) := by
    have hq : ⊤ ≤ (fibreInclusion k n ≫ chart k n 0) ⁻¹ᵁ (tautologicalSpace k n).hom ⁻¹ᵁ
        chartOverlap k := by
      rw [preimage_chartOverlap]
      exact fun x _ => ⟨x, rfl⟩
    refine (bijective_appLE _ (preimage_chartOverlap k n) hq).1 ?_
    rw [map_mul, appLE_restrictFun, appLE_restrictFun, appLE_restrictFun,
      ← appLE_appLE _ _ rfl (top_le_preimage k n 0) le_top _ (fibreCoordinate k n 0 l),
      ← appLE_appLE _ _ (fibreInclusion_chart k n).symm (top_le_preimage k n 1) le_top _
        (fibreCoordinate k n 1 l), chart_fibreCoordinate, chart_fibreCoordinate]
    have hinc : (fibreInclusion k n).appLE ⊤ ⊤ le_top (AffineSpace.coord _ l) =
        AffineSpace.coord _ l := by
      rw [show (fibreInclusion k n).appLE ⊤ ⊤ le_top = (fibreInclusion k n).appTop from
        Scheme.Hom.appLE_eq_app _]
      exact AffineSpace.map_appTop_coord _ _
    have htr : (fibreTransition k n).appLE ⊤ ⊤ le_top (AffineSpace.coord _ l) =
        (𝔸(n; chartOverlap k) ↘ chartOverlap k).appTop (overlapRatio k) *
          AffineSpace.coord _ l :=
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app (fibreTransition k n) (U := ⊤)) _).trans
        (fibreTransition_appTop_coord k n l)
    have h0 : ⊤ ≤ (fibreInclusion k n ≫ chart k n 0) ⁻¹ᵁ (tautologicalSpace k n).hom ⁻¹ᵁ
        standardChart k 0 :=
      hq.trans (Scheme.Hom.preimage_mono _ (Scheme.Hom.preimage_mono _ inf_le_left))
    have hp : 𝔸(n; chartOverlap k) ↘ chartOverlap k ≫ (chartOverlap k).ι =
        (fibreInclusion k n ≫ chart k n 0) ≫ (tautologicalSpace k n).hom := by
      simp
    have hratio : (fibreInclusion k n ≫ chart k n 0).appLE _ ⊤ h0
          ((tautologicalSpace k n).hom.app (standardChart k 0) (coordinateRatio k 0 1)) =
        (𝔸(n; chartOverlap k) ↘ chartOverlap k).appTop (overlapRatio k) := by
      rw [← Scheme.Hom.appLE_eq_app, appLE_appLE _ _ rfl le_rfl h0 h0]
      refine Eq.trans ?_ (congrArg (fun m => m (overlapRatio k)) (Scheme.Hom.appLE_eq_app
        (𝔸(n; chartOverlap k) ↘ chartOverlap k) (U := ⊤)))
      exact (appLE_appLE (U := standardChart k 0) (V := ⊤) _ _ hp (fun x _ => x.2.1) le_top h0
        (coordinateRatio k 0 1)).symm
    rw [hinc, htr]
    exact congrArg (· * _) hratio.symm
  have hT : T ≤ (tautologicalSpace k n).hom ⁻¹ᵁ chartOverlap k := fun x hx => ⟨h₀ hx, h₁ hx⟩
  have := congrArg (restrictFun hT) key
  rwa [map_mul, restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_restrictFun] at this

/-- The fibre coordinates change by the transition functions of the tautological line. -/
theorem fibreCoordinate_eq (l : n) (i j : Fin 2) {T : (tautologicalSpace k n).left.Opens}
    (hi : T ≤ (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i)
    (hj : T ≤ (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k j) :
    restrictFun hj (fibreCoordinate k n j l) =
      restrictFun (le_inf hi hj) (tautologicalTransition (tautologicalSpace k n).hom i j) *
        restrictFun hi (fibreCoordinate k n i l) := by
  rw [restrictFun_tautologicalTransition _ i j hi hj]
  have hself : ∀ i, coordinateRatio k i i = 1 := coordinateRatio_self_eq_one k
  fin_cases i <;> fin_cases j
  · simp [hself]
  · exact fibreCoordinate_one k n l hi hj
  · have h := restrictFun_app_coordinateRatio_mul (tautologicalSpace k n).hom 1 0 1 hi hj
    simp only [hself, map_one] at h
    refine Eq.trans ?_ (congrArg (_ * ·) (fibreCoordinate_one k n l hj hi)).symm
    rw [← mul_assoc]
    exact (one_mul _).symm.trans (congrArg (· * _) h.symm)
  · simp [hself]

variable {k n}

/-- The pull back of the transition functions of the tautological line. -/
theorem appLE_tautologicalTransition {C D : Scheme.{0}} (g : D ⟶ C)
    {φ : C ⟶ (projectiveLine k).left} {φ' : D ⟶ (projectiveLine k).left} (hφ : g ≫ φ = φ') (i j : Fin 2) {V : D.Opens}
    (hV : V ≤ g ⁻¹ᵁ (φ ⁻¹ᵁ standardChart k i ⊓ φ ⁻¹ᵁ standardChart k j))
    (hV' : V ≤ φ' ⁻¹ᵁ standardChart k i ⊓ φ' ⁻¹ᵁ standardChart k j) :
    g.appLE _ V hV (tautologicalTransition φ i j) =
      restrictFun hV' (tautologicalTransition φ' i j) := by
  refine (appLE_restrictFun g inf_le_left hV _).trans ?_
  refine Eq.trans ?_ (restrictFun_restrictFun _ _ _).symm
  rw [← Scheme.Hom.appLE_eq_app, ← Scheme.Hom.appLE_eq_app, restrictFun_appLE]
  exact appLE_appLE g φ hφ _ _ _ _

/-- The sections of the tautological line that a map to the total space gives. -/
def fibreSection {T : Over (projectiveLine k).left} (ψ : T ⟶ tautologicalSpace k n) (l : n) :
    Γ(pullbackTautologicalLine T.hom, ⊤) :=
  have h (i : Fin 2) : T.hom ⁻¹ᵁ standardChart k i ≤
      ψ.left ⁻¹ᵁ (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i := by
    rw [← Over.w ψ]
    exact le_rfl
  (⟨fun i => ψ.left.appLE _ _ (inf_le_right.trans (h i)) (fibreCoordinate k n i l),
    fun i j V hV hi hj => by
      have hW : V ≤ ψ.left ⁻¹ᵁ ((tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i ⊓
        (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k j) := fun x hx => ⟨h i (hi hx), h j (hj hx)⟩
      rw [restrictFun_appLE, restrictFun_appLE, ← appLE_restrictFun ψ.left inf_le_right hW,
        fibreCoordinate_eq k n l i j inf_le_left inf_le_right, map_mul, appLE_restrictFun,
        appLE_restrictFun, appLE_tautologicalTransition ψ.left (Over.w ψ) i j _ (le_inf hi hj)]⟩ :
    cocycleSections (fun i => T.hom ⁻¹ᵁ standardChart k i) (tautologicalTransition T.hom) ⊤)

/-- The component of a section of the tautological line over a chart. -/
abbrev component {C : Scheme.{0}} {φ : C ⟶ (projectiveLine k).left}
    (s : Γ(pullbackTautologicalLine φ, ⊤)) (i : Fin 2) : Γ(C, ⊤ ⊓ φ ⁻¹ᵁ standardChart k i) :=
  (show cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) ⊤ from s).1 i

/-- The components of these sections are the pulled back fibre coordinates. -/
theorem component_fibreSection {T : Over (projectiveLine k).left} (ψ : T ⟶ tautologicalSpace k n)
    (l : n) (i : Fin 2) (h) : component (fibreSection ψ l) i =
      ψ.left.appLE _ _ h (fibreCoordinate k n i l) :=
  rfl

/-- A map to the total space over the line respects the charts. -/
theorem preimage_le {T : Over (projectiveLine k).left} (ψ : T ⟶ tautologicalSpace k n) (i : Fin 2) :
    T.hom ⁻¹ᵁ standardChart k i ≤ ψ.left ⁻¹ᵁ (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i := by
  rw [← Over.w ψ]
  exact le_rfl

variable (k n) in
/-- The sections that the identity gives are the fibre coordinates. -/
theorem component_fibreSection_id (i : Fin 2) (l : n) :
    component (fibreSection (𝟙 (tautologicalSpace k n)) l) i =
      restrictFun inf_le_right (fibreCoordinate k n i l) := by
  refine (component_fibreSection (𝟙 (tautologicalSpace k n)) l i inf_le_right).trans ?_
  simp only [Over.id_left]
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
  rfl

/-- The coordinates of a map to the total space in a chart are the components of its sections. -/
theorem appTop_coord_eq {T : Over (projectiveLine k).left} (ψ : T ⟶ tautologicalSpace k n)
    {i : Fin 2} {Z : Scheme.{0}} {z : Z ⟶ T.left} {a : Z ⟶ 𝔸(n; standardChart k i)}
    (ha : a ≫ chart k n i = z ≫ ψ.left) (hz : ⊤ ≤ z ⁻¹ᵁ (⊤ ⊓ T.hom ⁻¹ᵁ standardChart k i)) (l : n) :
    a.appTop (AffineSpace.coord _ l) = z.appLE _ ⊤ hz (component (fibreSection ψ l) i) := by
  have h : ⊤ ⊓ T.hom ⁻¹ᵁ standardChart k i ≤
      ψ.left ⁻¹ᵁ (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i :=
    inf_le_right.trans (preimage_le ψ i)
  have h' : ⊤ ≤ (z ≫ ψ.left) ⁻¹ᵁ (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i :=
    fun x hx => h (hz hx)
  rw [component_fibreSection ψ l i h, appLE_appLE z ψ.left rfl h hz h', ← chart_fibreCoordinate]
  refine Eq.trans ?_ (appLE_appLE a (chart k n i) ha (top_le_preimage k n i) le_top h' _)
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app a (U := ⊤)) _).symm

/-- The sections determine the map. -/
theorem hom_ext {T : Over (projectiveLine k).left} {ψ ψ' : T ⟶ tautologicalSpace k n}
    (h : ∀ l, fibreSection ψ l = fibreSection ψ' l) : ψ = ψ' := by
  refine Over.OverMorphism.ext (Scheme.Cover.hom_ext (T.left.openCoverOfIsOpenCover
    (fun i => T.hom ⁻¹ᵁ standardChart k i) (iSup_preimage_standardChart T.hom)) _ _ fun i => ?_)
  show (T.hom ⁻¹ᵁ standardChart k i).ι ≫ ψ.left = (T.hom ⁻¹ᵁ standardChart k i).ι ≫ ψ'.left
  have hover : ∀ (ψ : T ⟶ tautologicalSpace k n), T.hom ∣_ standardChart k i ≫
      (standardChart k i).ι = ((T.hom ⁻¹ᵁ standardChart k i).ι ≫ ψ.left) ≫
        (tautologicalSpace k n).hom := fun ψ => by
    rw [morphismRestrict_ι, Category.assoc, Over.w ψ]
  have ha : ∀ ψ, (isPullback_chart k n i).lift _ _ (hover ψ) ≫ chart k n i =
      (T.hom ⁻¹ᵁ standardChart k i).ι ≫ ψ.left := fun ψ => (isPullback_chart k n i).lift_snd _ _ _
  have hz : ⊤ ≤ (T.hom ⁻¹ᵁ standardChart k i).ι ⁻¹ᵁ (⊤ ⊓ T.hom ⁻¹ᵁ standardChart k i) :=
    fun x _ => ⟨trivial, x.2⟩
  rw [← ha ψ, ← ha ψ']
  refine congrArg (· ≫ chart k n i) (AffineSpace.hom_ext ?_ fun l => ?_)
  · exact ((isPullback_chart k n i).lift_fst _ _ _).trans
      ((isPullback_chart k n i).lift_fst _ _ _).symm
  · rw [appTop_coord_eq ψ (ha ψ) hz, appTop_coord_eq ψ' (ha ψ') hz, h]

/-- Maps into the two charts agree when their coordinates change by the ratio. -/
theorem comp_chart_eq {Z : Scheme.{0}} {p : Z ⟶ (projectiveLine k).left}
    {a : Z ⟶ 𝔸(n; standardChart k 0)} {b : Z ⟶ 𝔸(n; standardChart k 1)}
    (ha : a ≫ 𝔸(n; standardChart k 0) ↘ standardChart k 0 ≫ (standardChart k 0).ι = p)
    (hb : b ≫ 𝔸(n; standardChart k 1) ↘ standardChart k 1 ≫ (standardChart k 1).ι = p)
    (hp : ⊤ ≤ p ⁻¹ᵁ standardChart k 0)
    (h : ∀ l, b.appTop (AffineSpace.coord _ l) =
      p.appLE _ ⊤ hp (coordinateRatio k 0 1) * a.appTop (AffineSpace.coord _ l)) :
    a ≫ chart k n 0 = b ≫ chart k n 1 := by
  have hr : Set.range p ⊆ Set.range (chartOverlap k).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    refine ⟨hp (x := z) trivial, ?_⟩
    rw [← hb]
    exact ((b ≫ 𝔸(n; standardChart k 1) ↘ standardChart k 1) z).2
  let c := IsOpenImmersion.lift (chartOverlap k).ι p hr
  have hc : c ≫ (chartOverlap k).ι = p := IsOpenImmersion.lift_fac _ _ _
  let m : Z ⟶ 𝔸(n; chartOverlap k) :=
    AffineSpace.homOfVector c fun l => a.appTop (AffineSpace.coord _ l)
  have hma : m ≫ fibreInclusion k n = a := by
    refine AffineSpace.hom_ext ((cancel_mono (standardChart k 0).ι).1 ?_) fun l => ?_
    · simp [m, hc, ha]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
        AffineSpace.homOfVector_appTop_coord]
  have hmb : m ≫ fibreTransition k n = b := by
    refine AffineSpace.hom_ext ((cancel_mono (standardChart k 1).ι).1 ?_) fun l => ?_
    · simp [m, hc, hb, fibreTransition, fibreScaling]
    · rw [h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, fibreTransition_appTop_coord, map_mul,
        AffineSpace.homOfVector_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        AffineSpace.homOfVector_over]
      refine congrArg (· * _) (Eq.trans ?_ (appLE_appLE (U := standardChart k 0) (V := ⊤) c
        (chartOverlap k).ι hc (fun x _ => x.2.1) le_top hp (coordinateRatio k 0 1)))
      exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app c (U := ⊤)) _).symm
  rw [← hma, ← hmb, Category.assoc, Category.assoc, fibreInclusion_chart]

/-- The zero vectors over the two standard charts are the same points of the total space. -/
theorem zeroVector_chart_eq (k : Type) [Field k] (n : Type) {Z : Scheme.{0}} {i j : Fin 2}
    (a : Z ⟶ (standardChart k i).toScheme) (b : Z ⟶ (standardChart k j).toScheme)
    (h : a ≫ (standardChart k i).ι = b ≫ (standardChart k j).ι) :
    a ≫ AffineSpace.homOfVector (𝟙 _) 0 ≫ chart k n i =
      b ≫ AffineSpace.homOfVector (𝟙 _) 0 ≫ chart k n j := by
  have key (a : Z ⟶ (standardChart k 0).toScheme) (b : Z ⟶ (standardChart k 1).toScheme)
      (h : a ≫ (standardChart k 0).ι = b ≫ (standardChart k 1).ι) :
      a ≫ AffineSpace.homOfVector (𝟙 _) 0 ≫ chart k n 0 =
        b ≫ AffineSpace.homOfVector (𝟙 _) 0 ≫ chart k n 1 := by
    have h0 {i : Fin 2} (c : Z ⟶ (standardChart k i).toScheme) (l : n) :
        (c ≫ AffineSpace.homOfVector (𝟙 _) 0).appTop (AffineSpace.coord _ l) = 0 := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
        Pi.zero_apply, map_zero]
    rw [← Category.assoc, ← Category.assoc]
    refine comp_chart_eq (p := a ≫ (standardChart k 0).ι) (by simp) (by simp [h])
      (fun x _ => (a x).2) fun l => ?_
    rw [h0, h0, mul_zero]
  fin_cases i <;> fin_cases j
  · rw [(cancel_mono (standardChart k 0).ι).1 h]
  · exact key a b h
  · exact (key b a h.symm).symm
  · rw [(cancel_mono (standardChart k 1).ι).1 h]

/-- The preimage of a chart lies over the chart. -/
theorem top_le_chartPreimage {C : Scheme.{0}} (φ : C ⟶ (projectiveLine k).left) (i : Fin 2) :
    ⊤ ≤ (φ ⁻¹ᵁ standardChart k i).ι ⁻¹ᵁ (⊤ ⊓ φ ⁻¹ᵁ standardChart k i) :=
  fun x _ => ⟨trivial, x.2⟩

/-- The map of a family of sections over the preimage of a chart. -/
def localHom {C : Scheme.{0}} (φ : C ⟶ (projectiveLine k).left)
    (v : n → Γ(pullbackTautologicalLine φ, ⊤)) (i : Fin 2) :
    (φ ⁻¹ᵁ standardChart k i).toScheme ⟶ 𝔸(n; standardChart k i) :=
  AffineSpace.homOfVector (φ ∣_ standardChart k i) fun l =>
    (φ ⁻¹ᵁ standardChart k i).ι.appLE _ ⊤ (top_le_chartPreimage φ i) (component (v l) i)

/-- These maps agree on the overlap of the two preimages. -/
theorem localHom_chart_eq {C Z : Scheme.{0}} (φ : C ⟶ (projectiveLine k).left)
    (v : n → Γ(pullbackTautologicalLine φ, ⊤)) (a : Z ⟶ (φ ⁻¹ᵁ standardChart k 0).toScheme)
    (b : Z ⟶ (φ ⁻¹ᵁ standardChart k 1).toScheme)
    (hab : a ≫ (φ ⁻¹ᵁ standardChart k 0).ι = b ≫ (φ ⁻¹ᵁ standardChart k 1).ι) :
    a ≫ localHom φ v 0 ≫ chart k n 0 = b ≫ localHom φ v 1 ≫ chart k n 1 := by
  have ha : a ≫ φ ∣_ standardChart k 0 ≫ (standardChart k 0).ι =
      (a ≫ (φ ⁻¹ᵁ standardChart k 0).ι) ≫ φ := by
    rw [morphismRestrict_ι, Category.assoc]
  have hb : b ≫ φ ∣_ standardChart k 1 ≫ (standardChart k 1).ι =
      (a ≫ (φ ⁻¹ᵁ standardChart k 0).ι) ≫ φ := by
    rw [morphismRestrict_ι, hab, Category.assoc]
  have hp : ⊤ ≤ ((a ≫ (φ ⁻¹ᵁ standardChart k 0).ι) ≫ φ) ⁻¹ᵁ standardChart k 0 :=
    fun x _ => (a x).2
  rw [← Category.assoc, ← Category.assoc]
  refine comp_chart_eq (by rw [Category.assoc, localHom, AffineSpace.homOfVector_over_assoc, ha])
    (by rw [Category.assoc, localHom, AffineSpace.homOfVector_over_assoc, hb]) hp fun l => ?_
  have hz (i : Fin 2) {c : Z ⟶ (φ ⁻¹ᵁ standardChart k i).toScheme}
      (hc : c ≫ (φ ⁻¹ᵁ standardChart k i).ι = a ≫ (φ ⁻¹ᵁ standardChart k 0).ι)
      (h : ⊤ ≤ (a ≫ (φ ⁻¹ᵁ standardChart k 0).ι) ⁻¹ᵁ (⊤ ⊓ φ ⁻¹ᵁ standardChart k i)) :
      (c ≫ localHom φ v i).appTop (AffineSpace.coord _ l) =
        (a ≫ (φ ⁻¹ᵁ standardChart k 0).ι).appLE _ ⊤ h (component (v l) i) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, localHom,
      AffineSpace.homOfVector_appTop_coord]
    exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app c (U := ⊤)) _).symm.trans
      (appLE_appLE c _ hc (top_le_chartPreimage φ i) le_top h _)
  have h₀ : ⊤ ≤ (a ≫ (φ ⁻¹ᵁ standardChart k 0).ι) ⁻¹ᵁ (φ ⁻¹ᵁ standardChart k 0) :=
    fun x _ => (a x).2
  have h₁ : ⊤ ≤ (a ≫ (φ ⁻¹ᵁ standardChart k 0).ι) ⁻¹ᵁ (φ ⁻¹ᵁ standardChart k 1) := by
    rw [hab]
    exact fun x _ => (b x).2
  rw [hz 0 rfl fun x hx => ⟨trivial, h₀ hx⟩, hz 1 hab.symm fun x hx => ⟨trivial, h₁ hx⟩]
  have hW : ⊤ ≤ (a ≫ (φ ⁻¹ᵁ standardChart k 0).ι) ⁻¹ᵁ
      (φ ⁻¹ᵁ standardChart k 0 ⊓ φ ⁻¹ᵁ standardChart k 1) := fun x hx => ⟨h₀ hx, h₁ hx⟩
  have key := congrArg ((a ≫ (φ ⁻¹ᵁ standardChart k 0).ι).appLE _ ⊤ hW)
    ((show cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) ⊤ from
      v l).2 0 1 _ le_top inf_le_left inf_le_right)
  rw [map_mul, appLE_restrictFun, appLE_restrictFun, appLE_restrictFun] at key
  refine key.trans (congrArg (· * _) ((appLE_restrictFun _ inf_le_left hW _).trans ?_))
  rw [← Scheme.Hom.appLE_eq_app]
  exact appLE_appLE _ φ rfl le_rfl h₀ hp _

/-- **The universal property of the total space**: a map to it over the line is a family of sections
of the pulled back tautological line. -/
theorem existsUnique_hom (T : Over (projectiveLine k).left)
    (v : n → Γ(pullbackTautologicalLine T.hom, ⊤)) :
    ∃! ψ : T ⟶ tautologicalSpace k n, ∀ l, fibreSection ψ l = v l := by
  let U : Fin 2 → T.left.Opens := fun i => T.hom ⁻¹ᵁ standardChart k i
  let m (i : Fin 2) : openOver (U i) ⟶ tautologicalSpace k n :=
    Over.homMk (localHom T.hom v i ≫ chart k n i) (by
      simp [localHom, U])
  obtain ⟨ψ, hψ, -⟩ := existsUnique_openOver_glue (U := U) (iSup_preimage_standardChart T.hom) m
    fun i j Z a b hab => by
      have hab' : a.left ≫ (U i).ι = b.left ≫ (U j).ι := congrArg (fun f => f.left) hab
      refine Over.OverMorphism.ext ?_
      show a.left ≫ localHom T.hom v i ≫ chart k n i = b.left ≫ localHom T.hom v j ≫ chart k n j
      fin_cases i <;> fin_cases j
      · rw [(cancel_mono (U 0).ι).1 hab']
      · exact localHom_chart_eq T.hom v a.left b.left hab'
      · exact (localHom_chart_eq T.hom v b.left a.left hab'.symm).symm
      · rw [(cancel_mono (U 1).ι).1 hab']
  have h (l : n) : fibreSection ψ l = v l := by
    refine (Subtype.ext (funext fun i => ?_) : (show cocycleSections U
      (tautologicalTransition T.hom) ⊤ from fibreSection ψ l) = v l)
    refine (bijective_appLE (T.hom ⁻¹ᵁ standardChart k i).ι (by simp)
      (top_le_chartPreimage T.hom i)).1 ?_
    refine (appTop_coord_eq ψ (congrArg (fun f => f.left) (hψ i)).symm
      (top_le_chartPreimage T.hom i) l).symm.trans ?_
    exact AffineSpace.homOfVector_appTop_coord _ _ _
  exact ⟨ψ, h, fun ψ' h' => hom_ext fun l => (h' l).trans (h l).symm⟩

end tautologicalSpace

end StatementNotions.GromovWitten
