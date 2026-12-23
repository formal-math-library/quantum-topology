import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain
import Canon.Other.Proofs.Lemmas.Knot.Linking.LocalMeridianTurns

/-!
# Degrees of families of fields on cylinders over cycles

A family of nonvanishing vectors over a space, parametrised by a time, whose ends agree on a
subset, has a degree on the cylinder over each one-cycle of the subset. It is additive, kills
boundaries, measures the change of the degree of the two ends on a chain bounded by the cycle and
vanishes for families that come from a loop of vectors by an odd family of maps.

## Main definitions

* `Canon.FieldDegree.cylinderDegree`

## Main results

* `Canon.FieldDegree.sphereDegree_sub_eq_cylinderDegree`
* `Canon.FieldDegree.cylinderDegree_eq_of_homotopy`
* `Canon.FieldDegree.cylinderDegree_eq_zero_of_loop`
-/

noncomputable section

open Set

namespace Canon

namespace FieldDegree

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X}
  {G : C(X × ℝ, (EuclideanSpace ℝ (Fin 3)))} {z z' : singularChains X 1}

/-- The degree of a family of vectors on the cylinder over a one-chain. -/
def cylinderDegree (G : C(X × ℝ, (EuclideanSpace ℝ (Fin 3)))) (z : singularChains X 1) : ℤ :=
  sphereDegree (pushChain G 2 (prismChain X 1 1 z))

/-- The family at a given time. -/
def timeSlice (G : C(X × ℝ, (EuclideanSpace ℝ (Fin 3)))) (t : ℝ) : C(X, (EuclideanSpace ℝ (Fin 3)))
    :=
  G.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X t))

theorem pushChain_mem_punctured (hne : ∀ p, G p ≠ 0) {n : ℕ} (c : singularChains (X × ℝ) n) :
    pushChain G n c ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) n :=
  pushChain_mem G hne c

/-- The boundary of a family on a prism. -/
theorem singularBoundary_pushChain_prismChain (G : C(X × ℝ, (EuclideanSpace ℝ (Fin 3)))) {n : ℕ}
    (c : singularChains X (n + 1)) :
    singularBoundary (EuclideanSpace ℝ (Fin 3)) (n + 1)
        (pushChain G (n + 2) (prismChain X 1 (n + 1) c)) =
      pushChain (timeSlice G 1) (n + 1) c - pushChain (timeSlice G 0) (n + 1) c -
        pushChain G (n + 1) (prismChain X 1 n (singularBoundary X n c)) := by
  rw [← pushChain_singularBoundary, singularBoundary_prismChain, map_sub, map_sub,
    ← pushChain_comp, ← pushChain_comp]
  rfl

theorem pushChain_timeSlice_sub (hK : ∀ x ∈ K, G (x, 1) = G (x, 0)) {n : ℕ}
    {c : singularChains X n} (hc : c ∈ chainsWithin K n) :
    pushChain (timeSlice G 1) n c - pushChain (timeSlice G 0) n c = 0 :=
  sub_eq_zero.2 (pushChain_congr (fun x hx => hK x hx) hc)

theorem singularBoundary_cylinder (hK : ∀ x ∈ K, G (x, 1) = G (x, 0))
    (hz : z ∈ chainsWithin K 1) (hz0 : singularBoundary X 0 z = 0) :
    singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (pushChain G 2 (prismChain X 1 1 z)) = 0 := by
  rw [singularBoundary_pushChain_prismChain, pushChain_timeSlice_sub hK hz, hz0, map_zero,
    map_zero, sub_zero]

theorem cylinderDegree_add (hne : ∀ p, G p ≠ 0) (hK : ∀ x ∈ K, G (x, 1) = G (x, 0))
    (hz : z ∈ chainsWithin K 1) (hz0 : singularBoundary X 0 z = 0)
    (hz' : z' ∈ chainsWithin K 1) (hz'0 : singularBoundary X 0 z' = 0) :
    cylinderDegree G (z + z') = cylinderDegree G z + cylinderDegree G z' := by
  rw [cylinderDegree, map_add, map_add]
  exact sphereDegree_add (pushChain_mem_punctured hne _) (singularBoundary_cylinder hK hz hz0)
    (pushChain_mem_punctured hne _) (singularBoundary_cylinder hK hz' hz'0)

variable (K) in
/-- The one-cycles within a set. -/
def cyclesWithin : AddSubgroup (singularChains X 1) :=
  chainsWithin K 1 ⊓ (singularBoundary X 0).ker

/-- The degree on cylinders, on the cycles where the ends agree. -/
def cylinderHom (hne : ∀ p, G p ≠ 0) (hK : ∀ x ∈ K, G (x, 1) = G (x, 0)) :
    cyclesWithin K →+ ℤ :=
  AddMonoidHom.mk' (fun z => cylinderDegree G z) fun z z' =>
    cylinderDegree_add hne hK z.2.1 z.2.2 z'.2.1 z'.2.2

/-- Boundaries in the set where the ends agree have degree zero. -/
theorem cylinderDegree_boundary (hne : ∀ p, G p ≠ 0) (hK : ∀ x ∈ K, G (x, 1) = G (x, 0))
    {w : singularChains X 2} (hw : w ∈ chainsWithin K 2) :
    cylinderDegree G (singularBoundary X 1 w) = 0 := by
  have h := singularBoundary_pushChain_prismChain G w
  rw [pushChain_timeSlice_sub hK hw, zero_sub] at h
  rw [cylinderDegree, ← neg_eq_iff_eq_neg.2 h, ← map_neg]
  exact sphereDegree_boundary (neg_mem (pushChain_mem_punctured hne _))

/-- The degrees of the two ends on a chain differ by the degree on the cylinder over its
boundary. -/
theorem sphereDegree_sub_eq_cylinderDegree (hne : ∀ p, G p ≠ 0)
    (hK : ∀ x ∈ K, G (x, 1) = G (x, 0)) {S : singularChains X 2}
    (hS : singularBoundary X 1 S ∈ chainsWithin K 1)
        {cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = pushChain (timeSlice G 0) 1
        (singularBoundary X 1 S)) :
    sphereDegree (pushChain (timeSlice G 1) 2 S - cb) -
      sphereDegree (pushChain (timeSlice G 0) 2 S - cb) =
        cylinderDegree G (singularBoundary X 1 S) := by
  have hm : ∀ t, pushChain (timeSlice G t) 2 S ∈ chainsWithin
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 := fun t =>
    pushChain_mem _ (fun x => hne _) S
  have h := singularBoundary_pushChain_prismChain G S
  have hP : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1
      (pushChain G 2 (prismChain X 1 1 (singularBoundary X 1 S))) = 0 :=
    singularBoundary_cylinder hK hS (singularBoundary_boundary S)
  have e : pushChain (timeSlice G 1) 2 S - cb = (pushChain (timeSlice G 0) 2 S - cb) +
      (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (pushChain G 3 (prismChain X 1 2 S)) +
        pushChain G 2 (prismChain X 1 1 (singularBoundary X 1 S))) := by
    rw [h]; abel
  have h0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (pushChain (timeSlice G 0) 2 S - cb) = 0
      := by
    rw [map_sub, ← pushChain_singularBoundary, hb, sub_self]
  have hB : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1
      (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (pushChain G 3 (prismChain X 1 2 S))) = 0 :=
    singularBoundary_boundary _
  have hBm : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (pushChain G 3 (prismChain X 1 2 S)) ∈
      chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 :=
    singularBoundary_mem_chainsWithin (pushChain_mem_punctured hne _)
  rw [e, sphereDegree_add (sub_mem (hm 0) hcb) h0
      (add_mem hBm (pushChain_mem_punctured hne _)) (by rw [map_add, hB, hP, add_zero]),
    sphereDegree_add hBm hB (pushChain_mem_punctured hne _) hP,
    sphereDegree_boundary (pushChain_mem_punctured hne _)]
  simp [cylinderDegree]

theorem cylinderDegree_pushChain (f : C(Y, X)) (y : singularChains Y 1) :
    cylinderDegree G (pushChain f 1 y) =
      cylinderDegree (G.comp (f.prodMap (ContinuousMap.id ℝ))) y := by
  rw [cylinderDegree, cylinderDegree, ← pushChain_prismChain, ← pushChain_comp]

/-- A deformation of a family through families with equal ends keeps the degree. -/
theorem cylinderDegree_eq_of_homotopy (H : C((unitInterval × X) × ℝ, (EuclideanSpace ℝ (Fin 3))))
    (hne : ∀ p, H p ≠ 0)
    (hends : ∀ q, H (q, 1) = H (q, 0)) {G' : C(X × ℝ, (EuclideanSpace ℝ (Fin 3)))}
    (h0 : ∀ x t, H ((0, x), t) = G (x, t)) (h1 : ∀ x t, H ((1, x), t) = G' (x, t))
    (hz0 : singularBoundary X 0 z = 0) : cylinderDegree G z = cylinderDegree G' z := by
  let J : C(X × ℝ, unitInterval × X) :=
    ⟨fun p => (projIcc 0 1 zero_le_one p.2, p.1),
      (continuous_projIcc.comp continuous_snd).prodMk continuous_fst⟩
  let i : unitInterval → C(X, unitInterval × X) := fun s =>
    (ContinuousMap.const X s).prodMk (ContinuousMap.id X)
  have hi : ∀ (s : unitInterval) (t : ℝ), projIcc 0 1 zero_le_one t = s →
      J.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X t)) = i s := fun s t h =>
    ContinuousMap.ext fun x => Prod.ext h rfl
  have hJ : singularBoundary (unitInterval × X) 1 (pushChain J 2 (prismChain X 1 1 z)) =
      pushChain (i 1) 1 z - pushChain (i 0) 1 z := by
    rw [← pushChain_singularBoundary, singularBoundary_prismChain, hz0, map_zero, sub_zero,
      map_sub, ← pushChain_comp, ← pushChain_comp, hi 1 1 (projIcc_right _),
      hi 0 0 (projIcc_left _)]
  have hcyc : ∀ s, pushChain (i s) 1 z ∈ cyclesWithin (univ : Set (unitInterval × X)) := fun s =>
    ⟨by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _,
      show singularBoundary _ 0 (pushChain (i s) 1 z) = 0 by
        rw [← pushChain_singularBoundary, hz0, map_zero]⟩
  have hw : pushChain J 2 (prismChain X 1 1 z) ∈
      chainsWithin (univ : Set (unitInterval × X)) 2 := by
    rw [chainsWithin_univ]; exact AddSubgroup.mem_top _
  have h := cylinderDegree_boundary (G := H) hne (fun q _ => hends q) hw
  have e := map_sub (cylinderHom (G := H) (K := univ) hne fun q _ => hends q)
    ⟨_, hcyc 1⟩ ⟨_, hcyc 0⟩
  simp only [cylinderHom, AddMonoidHom.mk'_apply, AddSubgroup.coe_sub, ← hJ] at e
  rw [h, cylinderDegree_pushChain, cylinderDegree_pushChain,
    show H.comp ((i 1).prodMap (ContinuousMap.id ℝ)) = G' from
      ContinuousMap.ext fun p => h1 p.1 p.2,
    show H.comp ((i 0).prodMap (ContinuousMap.id ℝ)) = G from
      ContinuousMap.ext fun p => h0 p.1 p.2] at e
  exact (sub_eq_zero.1 e.symm).symm

/-- A loop of vectors carried by an odd family of maps has degree zero on cylinders. -/
theorem cylinderDegree_eq_zero_of_loop (T : C(X × (EuclideanSpace ℝ (Fin 3)),
    (EuclideanSpace ℝ (Fin 3))))
    (hT : ∀ x v, v ≠ 0 → T (x, v) ≠ 0) (hodd : ∀ x v, T (x, -v) = -T (x, v))
    (h : C(unitInterval, (EuclideanSpace ℝ (Fin 3)))) (hh : ∀ t, h t ≠ 0) (hh01 : h 0 = h 1)
    (hG : ∀ x t, G (x, t) = T (x, h (projIcc 0 1 zero_le_one t)))
    (hz0 : singularBoundary X 0 z = 0) : cylinderDegree G z = 0 := by
  have := simplyConnectedSpace_punctured
  let a : {v : (EuclideanSpace ℝ (Fin 3)) // v ≠ 0} := ⟨h 0, hh 0⟩
  let γ : Path a a :=
    { toFun := fun t => ⟨h t, hh t⟩
      continuous_toFun := h.continuous.subtype_mk _
      source' := rfl
      target' := Subtype.ext hh01.symm }
  let const : (EuclideanSpace ℝ (Fin 3)) → C(X × ℝ, (EuclideanSpace ℝ (Fin 3))) := fun v =>
    ⟨fun p => T (p.1, v), T.continuous.comp (continuous_fst.prodMk continuous_const)⟩
  obtain ⟨F⟩ : Path.Homotopic γ (Path.refl a) := SimplyConnectedSpace.paths_homotopic _ _
  have h1 : cylinderDegree G z = cylinderDegree (const a) z :=
    cylinderDegree_eq_of_homotopy
      ⟨fun q => T (q.1.2, (F (q.1.1, projIcc 0 1 zero_le_one q.2)).1),
        T.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (F.continuous.comp ((continuous_fst.comp
            continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)))))⟩
      (fun q => hT _ _ (F (q.1.1, projIcc 0 1 zero_le_one q.2)).2) (fun q => by simp)
      (fun x t => by simp [hG, γ]) (fun x t => by simp [const]) hz0
  let P := PathConnectedSpace.somePath a ⟨-(a : (EuclideanSpace ℝ (Fin 3))), neg_ne_zero.2 a.2⟩
  have h2 : cylinderDegree (const a) z = cylinderDegree (const (-(a : (EuclideanSpace ℝ (Fin 3)))))
      z :=
    cylinderDegree_eq_of_homotopy
      ⟨fun q => T (q.1.2, (P q.1.1).1),
        T.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (P.continuous.comp (continuous_fst.comp continuous_fst))))⟩
      (fun q => hT _ _ (P q.1.1).2) (fun q => rfl)
      (fun x t => by simp [const]) (fun x t => by simp [const]) hz0
  have hneg : const (-(a : (EuclideanSpace ℝ (Fin 3)))) =
      (⟨fun x => -x, continuous_neg⟩ : C((EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3)))).comp (const a) :=
    ContinuousMap.ext fun p => hodd p.1 a
  have h3 : cylinderDegree (const (-(a : (EuclideanSpace ℝ (Fin 3))))) z = -cylinderDegree
      (const a) z := by
    rw [cylinderDegree, hneg, pushChain_comp]
    refine sphereDegree_antipode (pushChain_mem_punctured (fun p => hT _ _ a.2) _) ?_
    exact singularBoundary_cylinder (K := univ) (fun _ _ => rfl)
      (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _) hz0
  omega

end FieldDegree

end Canon

end
