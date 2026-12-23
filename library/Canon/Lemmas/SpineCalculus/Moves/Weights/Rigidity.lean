/-
Rigidity of a region read by weights at the vertices.
-/
import Canon.Lemmas.SpineCalculus.Moves.ConeRigidity
import Canon.Lemmas.SpineCalculus.Moves.Weights.PointWeights

/-!
# Rigidity of a region by weights

Let two linked triangulations have the same tetrahedra off a region, tetrahedra with the same
vertices in it, and in each of them let the weights at the vertices separate the points of the
region. Then a homeomorphism that fixes the outside carries one to the other. If in a third
triangulation the region is a cone at one vertex, all its tetrahedra having a corner there, this
homeomorphism is isotopic to the identity.

## Main definitions

* `SpineCalculus.LinkedTriangulation.AgreesOff X Y R`: the same tetrahedra off `R`.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_carrying_of_weights`: the homeomorphism.
* `SpineCalculus.LinkedTriangulation.exists_isotopy_of_weights`: the isotopy.
-/

noncomputable section

open Set TuraevViro
open scoped unitInterval

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- Tetrahedra with the same corners give corresponding points the same weights. -/
theorem pointWeight_tetMap_eq {T T' : GluedTetrahedra M} (hT : T.IsQuasiRegular)
    (hT' : T'.IsQuasiRegular) {t : T.Tet} {t' : T'.Tet} {ρ : Equiv.Perm (Fin 4)}
    (h : ∀ a, cornerPoint hT' t' (ρ a) = cornerPoint hT t a) (x : stdSimplex ℝ (Fin 4)) :
    pointWeight hT' (tetMap hT' t' (renamePoint ρ x)) = pointWeight hT (tetMap hT t x) := by
  funext c
  rw [pointWeight_tetMap, pointWeight_tetMap, cornerWeight, cornerWeight, ← Equiv.sum_comp ρ]
  classical
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h a]
  exact if_congr Iff.rfl (congrArg x.1 (ρ.symm_apply_apply a)) rfl

/-- Tetrahedra with the same maps up to a renaming have the same corners. -/
theorem cornerPoint_eq_of_tetMap_eq {T T' : GluedTetrahedra M} {hT : T.IsQuasiRegular}
    {hT' : T'.IsQuasiRegular} {t : T.Tet} {t' : T'.Tet} {ρ : Equiv.Perm (Fin 4)}
    (h : ∀ x, tetMap hT t x = tetMap hT' t' (renamePoint ρ x)) (a : Fin 4) :
    cornerPoint hT' t' (ρ a) = cornerPoint hT t a := by
  have := h ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩
  rw [renamePoint_vertex] at this
  exact this.symm

/-- Tetrahedra of a region with the same vertices are equal if the weights separate its points. -/
theorem eq_of_range_cornerPoint_eq {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {R : Set M}
    (hinj : InjOn (pointWeight hT) R) {t u : T.Tet} (ht : t ∈ cellsIn hT R)
    (hu : u ∈ cellsIn hT R) (h : range (cornerPoint hT t) = range (cornerPoint hT u)) : t = u := by
  choose ρ hρ using fun a => h.subset (mem_range_self a)
  have hρi : Function.Injective ρ := fun a b e =>
    cornerPoint_injective hT t ((hρ a).symm.trans (e ▸ hρ b))
  have hmid :
      renamePoint (Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hρi))
        stdSimplex.barycenter =
      stdSimplex.barycenter := Subtype.ext rfl
  refine (eq_of_tetMap_eq_of_forall_ne_zero hT (renamePoint_barycenter_ne_zero 1)
    (hinj ht hu ?_ : _)).1
  rw [← pointWeight_tetMap_eq hT hT
    (ρ := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hρi)) hρ stdSimplex.barycenter,
    hmid]

namespace LinkedTriangulation

variable {X Y Z : LinkedTriangulation M} {R : Set M}

/-- Off the region `R` the tetrahedra of `X` are, up to renaming, tetrahedra of `Y`. -/
def AgreesOff (X Y : LinkedTriangulation M) (R : Set M) : Prop :=
  ∀ t, t ∉ cellsIn X.quasiRegular R → ∃ (u : Y.tri.Tet) (ρ : Equiv.Perm (Fin 4)),
    ∀ x, tetMap X.quasiRegular t x = tetMap Y.quasiRegular u (renamePoint ρ x)

/-- The tetrahedron off the region that agrees with one off it is off it. -/
theorem notMem_cellsIn_of_tetMap_eq {t : X.tri.Tet} {u : Y.tri.Tet} {ρ : Equiv.Perm (Fin 4)}
    (ht : t ∉ cellsIn X.quasiRegular R)
    (h : ∀ x, tetMap X.quasiRegular t x = tetMap Y.quasiRegular u (renamePoint ρ x)) :
    u ∉ cellsIn Y.quasiRegular R := fun hu => ht <| by
  show tetMap X.quasiRegular t stdSimplex.barycenter ∈ R
  rw [h]
  exact hu

/-- Agreeing off a region of the first is symmetric. -/
theorem AgreesOff.symm (hX : IsRegion X.quasiRegular R) (h : AgreesOff X Y R) :
    AgreesOff Y X R := by
  intro u hu
  obtain ⟨t, z, hz⟩ := exists_tetMap_eq X.quasiRegular
    (tetMap Y.quasiRegular u stdSimplex.barycenter)
  have ht : t ∉ cellsIn X.quasiRegular R := fun ht => hu <| by
    show tetMap Y.quasiRegular u stdSimplex.barycenter ∈ R
    rw [← hz]
    exact hX.tetMap_mem ht z
  obtain ⟨u', ρ, hρ⟩ := h t ht
  obtain rfl : u = u' := (eq_of_tetMap_eq_of_forall_ne_zero Y.quasiRegular
    (renamePoint_barycenter_ne_zero 1) (hz.symm.trans (hρ z) : _)).1
  exact ⟨t, ρ⁻¹, fun x => by rw [hρ, renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]⟩

/-- Agreeing off a region is transitive. -/
theorem AgreesOff.trans (h : AgreesOff X Y R) (h' : AgreesOff Y Z R) : AgreesOff X Z R := by
  intro t ht
  obtain ⟨u, ρ, hρ⟩ := h t ht
  obtain ⟨w, τ, hτ⟩ := h' u (notMem_cellsIn_of_tetMap_eq ht hρ)
  exact ⟨w, τ * ρ, fun x => by rw [hρ, hτ, renamePoint_renamePoint]⟩

/-- A point of a region that lies in a tetrahedron off it has the same weights in triangulations
that agree off it. -/
theorem AgreesOff.pointWeight_eq (h : AgreesOff X Y R) {t : X.tri.Tet}
    (ht : t ∉ cellsIn X.quasiRegular R) (x : stdSimplex ℝ (Fin 4)) :
    pointWeight Y.quasiRegular (tetMap X.quasiRegular t x) =
      pointWeight X.quasiRegular (tetMap X.quasiRegular t x) := by
  obtain ⟨u, ρ, hρ⟩ := h t ht
  conv_lhs => rw [hρ]
  exact pointWeight_tetMap_eq _ _ (cornerPoint_eq_of_tetMap_eq hρ) x

variable [T2Space M]

/-- Two linked triangulations with the same tetrahedra off a region and the same vertices of those
inside it, both separating its points by weights, are carried one to the other by a homeomorphism
that fixes the outside, the vertices and the points with the same weights in both. -/
theorem exists_carrying_of_weights (hYR : IsRegion Y.quasiRegular R)
    (hZR : IsRegion Z.quasiRegular R) (hoff : AgreesOff Y Z R)
    (hY : InjOn (pointWeight Y.quasiRegular) R) (hZ : InjOn (pointWeight Z.quasiRegular) R)
    (hcell : ∀ t ∈ cellsIn Y.quasiRegular R, ∃ u ∈ cellsIn Z.quasiRegular R,
      range (cornerPoint Z.quasiRegular u) = range (cornerPoint Y.quasiRegular t))
    (hcell' : ∀ u ∈ cellsIn Z.quasiRegular R, ∃ t ∈ cellsIn Y.quasiRegular R,
      range (cornerPoint Y.quasiRegular t) = range (cornerPoint Z.quasiRegular u))
    (hlink : Z.carrier = Y.carrier)
    (hlinkfix : ∀ p ∈ Y.carrier ∩ R, pointWeight Y.quasiRegular p = pointWeight Z.quasiRegular p) :
    ∃ h : M ≃ₜ M, Nonempty (Carrying h Y Z) ∧ (∀ p ∉ R, h p = p) ∧
      (∀ t a, h (cornerPoint Y.quasiRegular t a) = cornerPoint Y.quasiRegular t a) ∧
      ∀ p ∈ R, pointWeight Y.quasiRegular p = pointWeight Z.quasiRegular p → h p = p := by
  classical
  have hex : ∀ t, ∃ u π, (∀ a, cornerPoint Z.quasiRegular u (π a) =
      cornerPoint Y.quasiRegular t a) ∧
      (t ∈ cellsIn Y.quasiRegular R → u ∈ cellsIn Z.quasiRegular R) ∧
      (t ∉ cellsIn Y.quasiRegular R → u ∉ cellsIn Z.quasiRegular R ∧
        ∀ x, tetMap Y.quasiRegular t x = tetMap Z.quasiRegular u (renamePoint π x)) := by
    intro t
    by_cases ht : t ∈ cellsIn Y.quasiRegular R
    · obtain ⟨u, hu, hr⟩ := hcell t ht
      choose ρ hρ using fun a => hr.symm.subset (mem_range_self a)
      have hρi : Function.Injective ρ := fun a b e =>
        cornerPoint_injective Y.quasiRegular t ((hρ a).symm.trans (e ▸ hρ b))
      exact ⟨u, Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hρi), hρ, fun _ => hu,
        fun h => absurd ht h⟩
    · obtain ⟨u, π, hπ⟩ := hoff t ht
      exact ⟨u, π, cornerPoint_eq_of_tetMap_eq hπ, fun h => absurd h ht,
        fun _ => ⟨notMem_cellsIn_of_tetMap_eq ht hπ, hπ⟩⟩
  choose e π hcorner hin hout using hex
  have hrange : ∀ t, range (cornerPoint Z.quasiRegular (e t)) =
      range (cornerPoint Y.quasiRegular t) := fun t => by
    rw [← (π t).surjective.range_comp (cornerPoint Z.quasiRegular (e t))]
    exact congrArg range (funext (hcorner t))
  have hei : Function.Injective e := fun t t' he => by
    by_cases ht : t ∈ cellsIn Y.quasiRegular R
    · have ht' : t' ∈ cellsIn Y.quasiRegular R := by_contra fun h => (hout t' h).1 (he ▸ hin t ht)
      exact eq_of_range_cornerPoint_eq hY ht ht' (by rw [← hrange, ← hrange, he])
    · have ht' : t' ∉ cellsIn Y.quasiRegular R := fun h => (hout t ht).1 (he ▸ hin t' h)
      refine (eq_of_tetMap_eq_of_forall_ne_zero Y.quasiRegular
        (renamePoint_barycenter_ne_zero 1) (y := stdSimplex.barycenter) ?_).1
      show tetMap Y.quasiRegular t stdSimplex.barycenter =
        tetMap Y.quasiRegular t' stdSimplex.barycenter
      rw [(hout t ht).2, (hout t' ht').2, he]
      exact congrArg _ (Subtype.ext rfl)
  have hes : Function.Surjective e := fun u => by
    by_cases hu : u ∈ cellsIn Z.quasiRegular R
    · obtain ⟨t, ht, hr⟩ := hcell' u hu
      exact ⟨t, eq_of_range_cornerPoint_eq hZ (hin t ht) hu ((hrange t).trans hr)⟩
    · obtain ⟨t, ρ, hρ⟩ := hoff.symm hYR u hu
      have ht : t ∉ cellsIn Y.quasiRegular R := notMem_cellsIn_of_tetMap_eq hu hρ
      have h : tetMap Z.quasiRegular u (renamePoint 1 stdSimplex.barycenter) =
          tetMap Z.quasiRegular (e t) (renamePoint (π t) (renamePoint ρ stdSimplex.barycenter)) :=
        (hρ _).trans ((hout t ht).2 _)
      exact ⟨t, ((eq_of_tetMap_eq_of_forall_ne_zero Z.quasiRegular
        (renamePoint_barycenter_ne_zero 1) h).1).symm⟩
  -- the map from a triangulation to the other, in either direction
  have hmap : ∀ {A B : LinkedTriangulation M}, IsRegion A.quasiRegular R →
      IsRegion B.quasiRegular R → InjOn (pointWeight B.quasiRegular) R →
      ∀ (e : A.tri.Tet → B.tri.Tet) (π : A.tri.Tet → Equiv.Perm (Fin 4)),
      (∀ t a, cornerPoint B.quasiRegular (e t) (π t a) = cornerPoint A.quasiRegular t a) →
      (∀ t ∈ cellsIn A.quasiRegular R, e t ∈ cellsIn B.quasiRegular R) →
      (∀ t ∉ cellsIn A.quasiRegular R, ∀ x,
        tetMap A.quasiRegular t x = tetMap B.quasiRegular (e t) (renamePoint (π t) x)) →
      ∃ h : M → M, Continuous h ∧
        (∀ t x, h (tetMap A.quasiRegular t x) =
          tetMap B.quasiRegular (e t) (renamePoint (π t) x)) ∧
        (∀ p ∉ R, h p = p) ∧
        ∀ p ∈ R, h p ∈ R ∧ pointWeight B.quasiRegular (h p) = pointWeight A.quasiRegular p := by
    intro A B hA hB hinj e π hcorner hin hout
    have hD : ∀ t ∈ cellsIn A.quasiRegular R, ∀ x,
        tetMap B.quasiRegular (e t) (renamePoint (π t) x) ∈ R := fun t ht x =>
      hB.tetMap_mem (hin t ht) _
    let g : A.tri.Tet → stdSimplex ℝ (Fin 4) → M := fun t x =>
      tetMap B.quasiRegular (e t) (renamePoint (π t) x)
    have hmixed : ∀ {t u x y}, t ∈ cellsIn A.quasiRegular R →
        tetMap A.quasiRegular t x = tetMap A.quasiRegular u y → g t x = g u y :=
      fun {t u x y} ht hp => by
        refine hinj (hD t ht x) ?_ ?_
        · by_cases hu : u ∈ cellsIn A.quasiRegular R
          · exact hD u hu y
          · show tetMap B.quasiRegular (e u) (renamePoint (π u) y) ∈ R
            rw [← hout u hu, ← hp]
            exact hA.tetMap_mem ht x
        · rw [pointWeight_tetMap_eq A.quasiRegular _ (hcorner t),
            pointWeight_tetMap_eq A.quasiRegular _ (hcorner u), hp]
    have hg : ∀ t u x y, tetMap A.quasiRegular t x = tetMap A.quasiRegular u y → g t x = g u y :=
      fun t u x y hp => by
        by_cases ht : t ∈ cellsIn A.quasiRegular R
        · exact hmixed ht hp
        · by_cases hu : u ∈ cellsIn A.quasiRegular R
          · exact (hmixed hu hp.symm).symm
          · exact (hout t ht x).symm.trans (hp.trans (hout u hu y))
    have hh : ∀ t x, descend A.quasiRegular g (tetMap A.quasiRegular t x) = g t x := fun t x =>
      descend_tetMap A.quasiRegular
        (fun f x y hx hy => hg _ _ _ _ (tetMap_perm A.quasiRegular f hx hy).symm) t x
    refine ⟨descend A.quasiRegular g, ?_, hh, fun p hp => ?_, fun p hp => ?_⟩
    · let q : (Σ _ : A.tri.Tet, stdSimplex ℝ (Fin 4)) → M := fun z =>
        tetMap A.quasiRegular z.1 z.2
      have hq : Continuous q := continuous_sigma fun t => continuous_tetMap _ t
      rw [(hq.isClosedMap.isQuotientMap hq fun p =>
        let ⟨t, x, h⟩ := exists_tetMap_eq A.quasiRegular p
        ⟨⟨t, x⟩, h⟩).continuous_iff]
      refine Continuous.congr (continuous_sigma fun t => ?_) fun z => (hh z.1 z.2).symm
      have hc : Continuous fun (x : stdSimplex ℝ (Fin 4)) (a : Fin 4) =>
          x.1 ((π t).symm a) :=
        continuous_pi fun a => (continuous_apply _).comp continuous_subtype_val
      have hrc : Continuous (renamePoint (π t)) := hc.subtype_mk fun x => (renamePoint (π t) x).2
      exact (continuous_tetMap B.quasiRegular (e t)).comp hrc
    · obtain ⟨t, x, rfl⟩ := exists_tetMap_eq A.quasiRegular p
      rw [hh]
      exact (hout t (fun ht => hp (hA.tetMap_mem ht x)) x).symm
    · obtain ⟨t, ht, x, rfl⟩ := hA.exists_tetMap_eq hp
      rw [hh]
      exact ⟨hD t ht x, pointWeight_tetMap_eq A.quasiRegular _ (hcorner t) x⟩
  let E := Equiv.ofBijective e ⟨hei, hes⟩
  obtain ⟨f, hfc, hf, hfout, hfin⟩ :=
    hmap hYR hZR hZ e π hcorner hin fun t ht => (hout t ht).2
  obtain ⟨g, hgc, hg, -, -⟩ := hmap hZR hYR hY E.symm (fun t => (π (E.symm t))⁻¹) (fun u a => by
      obtain ⟨t, rfl⟩ := E.surjective u
      obtain ⟨b, rfl⟩ := (π t).surjective a
      rw [E.symm_apply_apply, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      exact (hcorner t b).symm)
    (fun u hu => by
      by_contra h
      obtain ⟨t, rfl⟩ := E.surjective u
      rw [E.symm_apply_apply] at h
      exact (hout t h).1 hu)
    (fun u hu x => by
      obtain ⟨t, rfl⟩ := E.surjective u
      have ht : t ∉ cellsIn Y.quasiRegular R := fun ht => hu (hin t ht)
      rw [E.symm_apply_apply, (hout t ht).2, renamePoint_renamePoint, mul_inv_cancel,
        renamePoint_one]
      rfl)
  have hgf : ∀ p, g (f p) = p := fun p => by
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq Y.quasiRegular p
    rw [hf, show e t = E t from rfl, hg, E.symm_apply_apply, renamePoint_renamePoint,
      inv_mul_cancel, renamePoint_one]
  have hfg : ∀ p, f (g p) = p := fun p => by
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq Z.quasiRegular p
    rw [hg, hf, show e (E.symm t) = t from E.apply_symm_apply t, renamePoint_renamePoint,
      mul_inv_cancel, renamePoint_one]
  let h : M ≃ₜ M :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
      continuous_toFun := hfc, continuous_invFun := hgc }
  have hfix : ∀ p ∈ R, pointWeight Y.quasiRegular p = pointWeight Z.quasiRegular p → h p = p :=
    fun p hp he => hZ (hfin p hp).1 hp ((hfin p hp).2.trans he)
  have hC : h '' Y.carrier = Z.carrier := by
    rw [hlink, Set.image_congr fun p hp => ?_, Set.image_id']
    by_cases hR : p ∈ R
    · exact hfix p hR (hlinkfix p ⟨hp, hR⟩)
    · exact hfout p hR
  let C : Carrying h Y Z := Carrying.ofImageCarrier E π hf hC
  exact ⟨h, ⟨C⟩, hfout, fun t a => (C.apply_cornerPoint t a).trans (hcorner t a), hfix⟩

/-- **Rigidity by weights.** If moreover the region is in `X` a cone at the vertex `v` that its
weights separate, and `Y` and `Z` give the same weights to the points of its base, then an isotopy
carries `Y` to `Z` and ends fixing the vertices. -/
theorem exists_isotopy_of_weights (hYR : IsRegion Y.quasiRegular R)
    (hZR : IsRegion Z.quasiRegular R) (hoff : AgreesOff Y Z R)
    (hY : InjOn (pointWeight Y.quasiRegular) R) (hZ : InjOn (pointWeight Z.quasiRegular) R)
    (hcell : ∀ t ∈ cellsIn Y.quasiRegular R, ∃ u ∈ cellsIn Z.quasiRegular R,
      range (cornerPoint Z.quasiRegular u) = range (cornerPoint Y.quasiRegular t))
    (hcell' : ∀ u ∈ cellsIn Z.quasiRegular R, ∃ t ∈ cellsIn Y.quasiRegular R,
      range (cornerPoint Y.quasiRegular t) = range (cornerPoint Z.quasiRegular u))
    (hlink : Z.carrier = Y.carrier)
    (hlinkfix : ∀ p ∈ Y.carrier ∩ R, pointWeight Y.quasiRegular p = pointWeight Z.quasiRegular p)
    (hXR : IsRegion X.quasiRegular R) (hXY : AgreesOff X Y R)
    (hX : InjOn (pointWeight X.quasiRegular) R) {v : M}
    (hv : ∀ t ∈ cellsIn X.quasiRegular R, ∃ a, cornerPoint X.quasiRegular t a = v)
    (hbase : ∀ p ∈ R, pointWeight X.quasiRegular p v = 0 →
      pointWeight Y.quasiRegular p = pointWeight Z.quasiRegular p) :
    ∃ h : I → M ≃ₜ M, Continuous (fun p : I × M => h p.1 p.2) ∧ h 0 = Homeomorph.refl M ∧
      Nonempty (Carrying (h 1) Y Z) ∧
      ∀ t a, h 1 (cornerPoint Y.quasiRegular t a) = cornerPoint Y.quasiRegular t a := by
  classical
  obtain ⟨k, hk, hkout, hkcorner, hkfix⟩ :=
    exists_carrying_of_weights hYR hZR hoff hY hZ hcell hcell' hlink hlinkfix
  set W := pointWeight X.quasiRegular with hWdef
  -- scaling towards the apex in one tetrahedron of the cone
  have hmove : ∀ t a, cornerPoint X.quasiRegular t a = v → ∀ (s : I) (x : stdSimplex ℝ (Fin 4)),
      W (tetMap X.quasiRegular t (towardsVertex a s x)) =
        fun c => (s : ℝ) * W (tetMap X.quasiRegular t x) c + if c = v then 1 - (s : ℝ) else 0 := by
    intro t a ha s x
    funext c
    by_cases hc : ∃ b, cornerPoint X.quasiRegular t b = c
    · obtain ⟨b, rfl⟩ := hc
      rw [hWdef, pointWeight_tetMap_cornerPoint, pointWeight_tetMap_cornerPoint]
      rcases eq_or_ne b a with rfl | hb
      · exact (towardsVertex_apply_self b s x).trans (by rw [if_pos ha]; rfl)
      · refine (towardsVertex_apply_of_ne hb s x).trans ?_
        rw [if_neg fun e : cornerPoint X.quasiRegular t b = v =>
          hb (cornerPoint_injective _ t (e.trans ha.symm)), add_zero]
        rfl
    · have hc' : ∀ b, cornerPoint X.quasiRegular t b ≠ c := fun b e => hc ⟨b, e⟩
      rw [hWdef, pointWeight_tetMap_of_ne _ hc', pointWeight_tetMap_of_ne _ hc', mul_zero,
        zero_add, if_neg fun e : c = v => hc' a (ha.trans e.symm)]
  have hscale : ∀ z : I × R, ∃ q : R, W q =
      fun c => (z.1 : ℝ) * W z.2 c + if c = v then 1 - (z.1 : ℝ) else 0 := by
    rintro ⟨s, p, hp⟩
    obtain ⟨t, ht, x, rfl⟩ := hXR.exists_tetMap_eq hp
    obtain ⟨a, ha⟩ := hv t ht
    exact ⟨⟨_, hXR.tetMap_mem ht (towardsVertex a s x)⟩, hmove t a ha s x⟩
  choose sc hsc using hscale
  have : CompactSpace R := isCompact_iff_compactSpace.1 hXR.isCompact
  have hemb : Topology.IsEmbedding fun p : R => W p := ((continuous_pi fun i =>
    (continuous_pointWeight _ i).comp continuous_subtype_val).isClosedEmbedding
      fun p q h => Subtype.ext (hX p.2 q.2 h)).isEmbedding
  have hscc : Continuous sc := by
    rw [hemb.continuous_iff]
    refine continuous_pi fun i => ?_
    refine Continuous.congr ?_ fun z => (congrFun (hsc z) i).symm
    refine ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_pointWeight _ i).comp (continuous_subtype_val.comp continuous_snd))).add ?_
    split_ifs
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    · exact continuous_const
  let r : C(R, I) := ⟨fun p => unitInterval.symm ⟨W p v, pointWeight_mem_Icc _ _ _⟩,
    unitInterval.continuous_symm.comp (((continuous_pointWeight _ v).comp
      continuous_subtype_val).subtype_mk _)⟩
  have hr : ∀ p : R, (r p : ℝ) = 1 - W p v := fun p => unitInterval.coe_symm_eq _
  let K : Set M := ⋃ t ∈ (cellsIn X.quasiRegular R)ᶜ, range (tetMap X.quasiRegular t)
  let V : Set R := {p | 0 < W p v ∧ (p : M) ∉ K}
  have himg : (Subtype.val : R → M) '' V = (K ∪ {m | W m v = 0})ᶜ := by
    ext m
    constructor
    · rintro ⟨p, ⟨hp, hpK⟩, rfl⟩
      simp only [mem_compl_iff, mem_union, not_or]
      exact ⟨hpK, hp.ne'⟩
    · intro hm
      simp only [mem_compl_iff, mem_union, not_or] at hm
      obtain ⟨t, x, rfl⟩ := exists_tetMap_eq X.quasiRegular m
      have ht : t ∈ cellsIn X.quasiRegular R := by_contra fun ht =>
        hm.1 (mem_biUnion (x := t) ht ⟨x, rfl⟩)
      exact ⟨⟨_, hXR.tetMap_mem ht x⟩,
        ⟨(pointWeight_mem_Icc _ _ _).1.lt_of_ne (Ne.symm hm.2), hm.1⟩, rfl⟩
  have hopen : IsOpen ((Subtype.val : R → M) '' V) := by
    rw [himg, isOpen_compl_iff]
    refine (Set.Finite.isClosed_biUnion (Set.toFinite _) fun t _ =>
      (isCompact_range (continuous_tetMap _ t)).isClosed).union ?_
    exact isClosed_eq (continuous_pointWeight _ v) continuous_const
  have hkR : ∀ p, k p ∈ R ↔ p ∈ R := fun p => by
    constructor <;> intro hp <;> by_contra h
    · exact h (hkout p h ▸ hp)
    · exact h ((k.injective (hkout _ h)).symm ▸ hp)
  let k' : R ≃ₜ R := k.subtype fun p => (hkR p).symm
  have h₀ : ∀ p q, sc (0, p) = sc (0, q) := fun p q => by
    refine Subtype.ext (hX (sc _).2 (sc _).2 ?_)
    rw [hsc, hsc]
    simp
  have h₁ : ∀ p, sc (1, p) = p := fun p => by
    refine Subtype.ext (hX (sc _).2 p.2 ?_)
    rw [hsc]
    simp
  have h₂ : ∀ s p, r (sc (s, p)) = s * r p := fun s p => by
    refine Subtype.ext ?_
    rw [Icc.coe_mul, hr, hr]
    show 1 - W (sc (s, p)) v = _
    rw [hsc]
    simp only [if_true]
    ring
  have h₃ : ∀ s, 0 < s → Function.Injective fun p => sc (s, p) := fun s hs p q h => by
    refine Subtype.ext (hX p.2 q.2 (funext fun c => ?_))
    have := congrFun ((hsc (s, p)).symm.trans ((congrArg (fun z : R => W z) h).trans
        (hsc (s, q)))) c
    simpa [(show (0 : ℝ) < s from hs).ne'] using this
  have h₄ : ∀ s p, r p ≤ s → ∃ q, sc (s, q) = p := fun s p hp => by
    obtain ⟨m, hm⟩ := p
    have hle : 1 - W m v ≤ s := by rw [← hr ⟨m, hm⟩]; exact hp
    obtain ⟨t, ht, y, rfl⟩ := hXR.exists_tetMap_eq hm
    obtain ⟨a, ha⟩ := hv t ht
    rw [← ha, hWdef, pointWeight_tetMap_cornerPoint] at hle
    obtain ⟨x, hx⟩ : ∃ x, towardsVertex a s x = y := by
      rcases eq_or_lt_of_le (unitInterval.nonneg' (t := s)) with rfl | hs
      · refine ⟨y, Subtype.ext (funext fun c => ?_)⟩
        have hsum := y.2.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hsum
        have h1 : (y : Fin 4 → ℝ) a = 1 := le_antisymm
          ((Finset.single_le_sum (fun i _ => y.2.1 i) (Finset.mem_univ a)).trans y.2.2.le)
          (by simpa using hle)
        replace h1 : y.1 a = 1 := h1
        rw [h1, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun i _ => y.2.1 i] at hsum
        rw [towardsVertex_zero]
        rcases eq_or_ne c a with rfl | hc
        · simp [h1]
        · simp [hc, hsum c (Finset.mem_erase.2 ⟨hc, Finset.mem_univ _⟩)]
      · exact exists_towardsVertex_eq a hs y hle
    refine ⟨⟨_, hXR.tetMap_mem ht x⟩, Subtype.ext (hX (sc _).2 hm ?_)⟩
    show W (sc _) = _
    rw [hsc]
    show _ = W (tetMap X.quasiRegular t y)
    rw [← hx, hmove t a ha]
  have h₅ : ∀ s p, 0 < s → p ∈ V → sc (s, p) ∈ V := fun s p hs hp => by
    obtain ⟨hp0, hpK⟩ := hp
    obtain ⟨m, hm⟩ := p
    refine ⟨?_, fun hK => hpK ?_⟩
    · show 0 < W (sc _) v
      rw [hsc]
      simp only [if_true]
      have h1 : (s : ℝ) ≤ 1 := s.2.2
      exact add_pos_of_pos_of_nonneg (mul_pos (show (0 : ℝ) < s from hs) hp0) (sub_nonneg.2 h1)
    · obtain ⟨t, ht, x, rfl⟩ := hXR.exists_tetMap_eq hm
      obtain ⟨a, ha⟩ := hv t ht
      have hq : (sc (s, ⟨_, hm⟩) : M) = tetMap X.quasiRegular t (towardsVertex a s x) :=
        hX (sc _).2 (hXR.tetMap_mem ht _) ((hsc _).trans (hmove t a ha s x).symm)
      change (sc (s, ⟨_, hm⟩) : M) ∈ K at hK
      rw [hq] at hK
      obtain ⟨u, hu, z, hz⟩ := mem_iUnion₂.1 hK
      obtain ⟨ρ, -, hρ⟩ := exists_face_of_tetMap_eq X.quasiRegular hz.symm
      show tetMap X.quasiRegular t x ∈ K
      refine mem_biUnion (x := u) hu ⟨renamePoint ρ x, (hρ x fun b hb => ?_).symm⟩
      change 0 < W _ v at hp0
      rw [← ha, hWdef, pointWeight_tetMap_cornerPoint] at hp0
      rcases eq_or_ne b a with rfl | hba
      · have hb := (towardsVertex_apply_self b s x).symm.trans hb
        exact absurd hb (add_pos_of_pos_of_nonneg (mul_pos (show (0 : ℝ) < s from hs) hp0)
          (sub_nonneg.2 s.2.2)).ne'
      · have hb := (towardsVertex_apply_of_ne hba s x).symm.trans hb
        exact (mul_eq_zero.1 hb).resolve_left (show (0 : ℝ) < s from hs).ne'
  have h₆ : ∀ p ∈ V, r p < 1 := fun p hp => by
    show (r p : ℝ) < 1
    rw [hr]
    linarith [hp.1]
  have h₇ : ∀ p ∉ V, k' p = p := fun p hp => by
    refine Subtype.ext (hkfix _ p.2 ?_)
    by_cases h0 : W p v = 0
    · exact hbase _ p.2 h0
    · have hK : (p : M) ∈ K := by_contra fun hK =>
        hp ⟨(pointWeight_mem_Icc _ _ _).1.lt_of_ne (Ne.symm h0), hK⟩
      obtain ⟨t, ht, x, hx⟩ := mem_iUnion₂.1 hK
      rw [← hx, hXY.pointWeight_eq ht, (hXY.trans hoff).pointWeight_eq ht]
  obtain ⟨H, hHc, hH0, hH1, hHout⟩ := exists_isotopy_of_cone (X := R) (φ := Subtype.val)
    continuous_subtype_val ⟨sc, hscc⟩ r h₀ h₁ h₂ h₃ h₄ h₅ h₆
    (fun p q _ h => Subtype.ext h) hopen k' h₇
  have h1 : H 1 = k := Homeomorph.ext fun p => by
    by_cases hp : p ∈ R
    · exact hH1 ⟨p, hp⟩
    · exact (hHout 1 p fun ⟨q, _, hq⟩ => hp (hq ▸ q.2)).trans (hkout p hp).symm
  exact ⟨H, hHc, hH0, h1 ▸ hk, fun t a => by rw [h1]; exact hkcorner t a⟩

end LinkedTriangulation

end SpineCalculus

end
