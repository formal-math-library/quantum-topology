/-
The element of the stalk of the vanishing cycles given by an oriented datum.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.SheetGenerator
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GermDatum

/-!
# Elements of oriented data

An oriented datum with `m` coordinates at a critical point with `k` common tangents gives a class
of the local cone in degree `m - 1`, so an element of the stalk of the cohomology sheaf of degree
`-k` of the vanishing cycles of the family.  It is unchanged on smaller neighbourhoods and under a
change of coordinate and root by one sign; where boxes form a basis of neighbourhoods it generates
freely and the stalks in the other degrees vanish.

## Main definitions

* `FarTopology.SkeinFloer.OrientedDatum.element`.

## Main results

* `FarTopology.SkeinFloer.exists_section_localConeClass`: local classes give local sections.
* `FarTopology.SkeinFloer.OrientedDatum.element_eq_of_sign`.
* `FarTopology.SkeinFloer.OrientedDatum.bijective_smul_element`.
* `FarTopology.SkeinFloer.OrientedDatum.isZero_stalk_of_ne`.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal AlgebraicTopology
open Matrix Set Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (K : Type) [Field K]

section

variable {U P : TopCat.{0}} (f φ : U → ℂ) (i : P ⟶ U) (n : ℤ) {j m : ℤ} (hm : n - 1 + j = m)

/-- The elements given by one class at the points over an open set are the germs of one section. -/
theorem exists_section_localConeClass (W : Opens U) (c : (localCone K f φ W).homology m) :
    ∃ s : ((twistedVanishingCycles K f φ i n).homology j).presheaf.obj
        (op ((Opens.map i).obj W)),
      ∀ (x : P) (hx : i x ∈ W), localConeClass K f φ i n hm W hx c =
        ((twistedVanishingCycles K f φ i n).homology j).presheaf.germ
          ((Opens.map i).obj W) x hx s := by
  obtain ⟨c, rfl⟩ := (bijective_homologyMap_valueConeIso K f φ W).2 c
  let ψ := (((presheafCone K f φ).sc m).mapHomologyIso (restrictedSheafify K i)).inv ≫
    (twistedHomologyIso K f φ i n hm).hom
  refine ⟨ψ.hom.app _ (sheafifiedSection K i ((presheafCone K f φ).homology m) W
    ((((presheafCone K f φ).sc m).mapHomologyIso (valueAt K W)).hom c)), fun x hx => ?_⟩
  refine (ConcreteCategory.congr_hom
    (homologyMap_valueConeIso_localConeClass K f φ i n hm W hx) c).trans ?_
  refine (congrArg ((moduleStalk K x).map (twistedHomologyIso K f φ i n hm).hom)
    (ConcreteCategory.congr_hom (classGerm_eq i (presheafCone K f φ) m W hx) c)).trans ?_
  refine (ConcreteCategory.congr_hom ((moduleStalk K x).map_comp
    (((presheafCone K f φ).sc m).mapHomologyIso (restrictedSheafify K i)).inv
    (twistedHomologyIso K f φ i n hm).hom) _).symm.trans ?_
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply ((Opens.map i).obj W) x hx ψ.hom _

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V} {k m : ℕ}

/-- The base of a family is Hausdorff. -/
instance t2Space_base (c : ChartFamily L) : T2Space c.base :=
  inferInstanceAs (T2Space ↥(zeroSection c.domain))

/-- The degrees of the stalk and of the local cone. -/
theorem degree_eq (e : Fin L.halfDim ≃ Fin m ⊕ Fin k) :
    (L.halfDim : ℤ) - 1 + -(k : ℤ) = (m : ℤ) - 1 := by
  have h : L.halfDim = m + k := by simpa using Fintype.card_congr e
  omega

variable {c : ChartFamily L} {e : Fin L.halfDim ≃ Fin m ⊕ Fin k}
  {ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ} {z : c.crit}

/-- A function of parameters and coordinates which is continuous on a set of the base, on it. -/
def coordMap (η : Coord c.paramDim × Coord L.halfDim → Fin m → ℂ) (W : Opens c.base)
    (h : ∀ w ∈ W, ContinuousAt η w.1) : C(W, Fin m → ℂ) :=
  ⟨fun w => η w.1.1, continuous_iff_continuousAt.2 fun w => (h w.1 w.2).comp
    (f := fun w : W => w.1.1) (continuous_subtype_val.comp continuous_subtype_val).continuousAt⟩

namespace OrientedDatum

variable (D : OrientedDatum c e ν z)

/-- The coordinate of a datum on a smaller open set. -/
def coordWithin {W : Opens c.base} (h : W ≤ D.nhd) : C(W, Fin m → ℂ) :=
  coordMap D.coord W fun w hw => (D.analyticAt_coord w (h hw)).continuousAt

/-- Its sum of squares is the generating function. -/
theorem sum_sq_coordWithin {W : Opens c.base} (h : W ≤ D.nhd) (w : W) :
    ∑ i, D.coordWithin h w i ^ 2 = c.gen w.1.1 :=
  (D.gen_eq w.1 (h w.2)).symm

/-- The class of the local cone of a datum. -/
def localClass : ↥((localCone K (fun w : c.base => c.gen w.1)
    (fun w : c.base => projectionRatio L c.map c.gen w.1) D.nhd).homology ((m : ℤ) - 1)) :=
  sheetGenerator K (fun w : c.base => c.gen w.1) D.root D.root_sq D.root_ne_zero
    (D.coordWithin le_rfl) (D.sum_sq_coordWithin le_rfl)

/-- **The element of the stalk of a datum.** -/
def element : (moduleStalk K z).obj ((c.vanishingCycles K).homology (-(k : ℤ))) :=
  localConeClass K _ _ c.critIncl L.halfDim (degree_eq e) D.nhd (x := z) D.mem (D.localClass K)

/-- The class of a restricted datum is the restricted class. -/
theorem localClass_restrict {W : Opens c.base} (hW : W ≤ D.nhd) (hz : z.1 ∈ W) :
    (D.restrict W hW hz).localClass K =
      HomologicalComplex.homologyMap (localConeRes K _ _ hW) ((m : ℤ) - 1) (D.localClass K) :=
  (localConeRes_sheetGenerator D.root D.root_sq D.root_ne_zero hW _ _ _ (fun _ => rfl)
    (D.coordWithin le_rfl) (D.sum_sq_coordWithin le_rfl) _ _ (fun _ => rfl)).symm

/-- A restricted datum has the same element. -/
theorem element_restrict {W : Opens c.base} (hW : W ≤ D.nhd) (hz : z.1 ∈ W) :
    (D.restrict W hW hz).element K = D.element K := by
  rw [element, localClass_restrict]
  exact localConeClass_res K _ _ c.critIncl L.halfDim (degree_eq e) hW hz _

variable {D}

/-- **Two data differing by one sign**, in the root and in the coordinate, have the same
element. -/
theorem element_eq_of_sign {D' : OrientedDatum c e ν z} (W : Opens c.base) (h₁ : W ≤ D.nhd)
    (h₂ : W ≤ D'.nhd) (hz : z.1 ∈ W) (hW : ∀ n, pointClasses K W n = ⊤) {εC : ℂ} {εK : K}
    (hε : εC = 1 ∧ εK = 1 ∨ εC = -1 ∧ εK = -1)
    (hroot : ∀ (w : c.base) (hw : w ∈ W), D'.root ⟨w, h₂ hw⟩ = εC * D.root ⟨w, h₁ hw⟩)
    (hcoord : IsCoordSign K (f := fun w : c.base => c.gen w.1) (D.coordWithin h₁)
      (D'.coordWithin h₂) (D.sum_sq_coordWithin h₁) (D'.sum_sq_coordWithin h₂) εK) :
    D'.element K = D.element K := by
  rw [← D.element_restrict K h₁ hz, ← D'.element_restrict K h₂ hz]
  let φ : c.base → ℂ := fun w => projectionRatio L c.map c.gen w.1
  let r : C(W, ℂ) := D.root.comp ⟨Set.inclusion h₁, continuous_inclusion h₁⟩
  let r' : C(W, ℂ) := D'.root.comp ⟨Set.inclusion h₂, continuous_inclusion h₂⟩
  have hr : ∀ u, r u ^ 2 = φ u.1 := fun u => D.root_sq ⟨u.1, h₁ u.2⟩
  have h0 : ∀ u, r u ≠ 0 := fun u => D.root_ne_zero _
  have hr' : ∀ u, r' u ^ 2 = φ u.1 := fun u => D'.root_sq ⟨u.1, h₂ u.2⟩
  have h0' : ∀ u, r' u ≠ 0 := fun u => D'.root_ne_zero _
  refine congrArg (localConeClass K _ _ c.critIncl L.halfDim (degree_eq e) W hz) ?_
  refine (sheetGenerator_of_related (k := K) r' hr' h0' hW hcoord).trans ?_
  change _ = sheetGenerator K (fun w : c.base => c.gen w.1) r hr h0
    (D.coordWithin h₁) (D.sum_sq_coordWithin h₁)
  rcases hε with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : r' = r := ContinuousMap.ext fun w => (hroot w.1 w.2).trans (one_mul _)
    simp only [this, one_smul]
  · have e1 : r' = -r := ContinuousMap.ext fun w => (hroot w.1 w.2).trans (neg_one_mul _)
    simp only [e1]
    rw [sheetGenerator_neg r hr h0, neg_one_smul, neg_neg]

variable (D)

/-- **The element generates freely** when boxes of the coordinate form a basis at the point. -/
theorem bijective_smul_element (hbox : ∀ N : Opens c.base, z.1 ∈ N → ∃ (W : Opens c.base)
      (h : W ≤ D.nhd), z.1 ∈ W ∧ W ≤ N ∧ (∀ n, pointClasses K W n = ⊤) ∧
        IsCoordBox K (f := fun w : c.base => c.gen w.1) (D.coordWithin h)
          (D.sum_sq_coordWithin h)) :
    Function.Bijective fun a : K => a • D.element K := by
  refine localConeClass_smul_bijective K _ _ c.critIncl L.halfDim (degree_eq e) (x := z) D.mem
    (D.localClass K) fun N hN => ?_
  obtain ⟨W, h, hz, hWN, hW, hb⟩ := hbox N hN
  refine ⟨W, h, hWN, hz, ?_⟩
  rw [← D.localClass_restrict K h hz]
  have : Nonempty W := ⟨⟨z.1, hz⟩⟩
  exact bijective_smul_sheetGenerator _ _ _ hW hb

/-- **In the other degrees the stalk vanishes** when boxes form a basis at the point. -/
theorem isZero_stalk_of_ne (hbox : ∀ N : Opens c.base, z.1 ∈ N → ∃ (W : Opens c.base)
      (h : W ≤ D.nhd), z.1 ∈ W ∧ W ≤ N ∧ (∀ n, pointClasses K W n = ⊤) ∧
        IsCoordBox K (f := fun w : c.base => c.gen w.1) (D.coordWithin h)
          (D.sum_sq_coordWithin h)) {j : ℤ} (hj : j ≠ -(k : ℤ)) :
    IsZero ((moduleStalk K z).obj ((c.vanishingCycles K).homology j)) := by
  have hne : (L.halfDim : ℤ) - 1 + j ≠ (m : ℤ) - 1 := by
    rw [← degree_eq e]
    omega
  refine @ModuleCat.isZero_of_subsingleton K _ _ (subsingleton_of_forall_eq 0 fun s => ?_)
  obtain ⟨N, hN, a, rfl⟩ := exists_localConeClass_eq K (fun w : c.base => c.gen w.1)
    (fun w : c.base => projectionRatio L c.map c.gen w.1) c.critIncl (L.halfDim : ℤ)
    (j := j) rfl s
  obtain ⟨W, h, hz, hWN, hW, hb⟩ := hbox N hN
  have : Nonempty W := ⟨⟨z.1, hz⟩⟩
  have hE := isZero_homology_localCone_of_ne
    (φ := fun w : c.base => projectionRatio L c.map c.gen w.1)
    (D.root.comp ⟨Set.inclusion h, continuous_inclusion h⟩ : C(W, ℂ))
    (fun u => D.root_sq ⟨u.1, h u.2⟩) (fun u => D.root_ne_zero _) hW hb hne
  have := ModuleCat.subsingleton_of_isZero hE
  refine (localConeClass_res K _ _ c.critIncl L.halfDim rfl hWN (x := z) hz a).symm.trans ?_
  exact (congrArg _ (Subsingleton.elim _ (0 : ↥((localCone K _ _ W).homology _)))).trans
    (map_zero _)

end OrientedDatum

end FarTopology.SkeinFloer

end
