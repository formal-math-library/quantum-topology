/-
The blob complex of labelled points in degree zero.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Homologous
import Canon.Lemmas.StatementNotions.PLFields.Points
import Canon.Lemmas.StatementNotions.PLSkeinModule.Boundary

/-!
# Labelled points in degree zero

Let the fields be finitely many points with labels in a commutative algebra `A`, and let the local
relations be those of an ideal `J`.  On a manifold that is obtained by gluing a ball to itself, for
instance on a circle, the homology of degree zero of the blob complex is `A ⧸ J`.

## Main results

* `PLBlob.LocalRelations.exists_labelProd_hom`: the product of the labels identifies the homology of
  degree zero with the algebra of labels.
* `PLBlob.LocalRelations.nonempty_homotopy_ofField_iff`: the chain maps of two fields are homotopic
  if and only if the products of their labels agree.
-/

open Set Function CategoryTheory

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ}

/-- The image of the boundary under a gluing decomposition is nowhere dense. -/
theorem GluingSequence.dense_compl_image {k : ℕ} {M W : Manifold k} (h : GluingSequence M W) :
    Dense (h.proj '' M.rim)ᶜ := by
  refine (h.proj_surjective.denseRange.dense_image h.isPL_proj.continuous M.dense_compl_rim).mono ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact hx (h.eq_of_proj_eq hx hxy.symm ▸ hy)

/-- There is one field of labelled points on a manifold of smaller dimension. -/
theorem points_eq_of_lt {A : Type} [One A] {k : ℕ} {X : Manifold k} (hk : k < n)
    (x y : (points n A).Field X) : x = y :=
  Subtype.ext ((x.2.2.2.2 hk).trans (y.2.2.2.2 hk).symm)

/-- Labelled points split along a gluing decomposition if none of them lies on the image of the
boundary. -/
theorem exists_splits_points {A : Type} [One A] {k : ℕ} {M W : Manifold k}
    (h : GluingSequence M W) {w : (points n A).Field W}
    (hw : ∀ p ∈ M.rim, w.1 (h.proj p) = 1) : ∃ m, (points n A).Splits h w m := by
  induction h with
  | homeo e => exact ⟨pullPoints w e (EquivLike.injective e).injOn hw, rfl⟩
  | glue g h ih =>
    obtain ⟨z, hz⟩ := ih (w := w) fun p hp => by
      obtain ⟨q, rfl⟩ := g.proj_surjective p
      exact hw q (g.mem_range_incl_of_proj hp)
    have hz' : z.1 = w.1 ∘ h.proj := hz.restricts_proj
    have h1 (p) (hp : p ∈ Manifold.rim _) : z.1 (g.proj p) = 1 := (congrFun hz' _).trans (hw p hp)
    exact ⟨pullPoints z g.proj (fun p hp _ _ => g.eq_of_proj_eq fun hr => hp (h1 p hr)) h1, z, hz,
      rfl⟩

/-- **Cutting a manifold open to a ball** off finitely many points in the interior. -/
theorem exists_isCut_points {A : Type} [One A] {B X : Manifold (n + 1)} (hB : B.IsBall)
    (h : GluingSequence B X) {P : Set X} (hP : P.Finite) (hPX : Disjoint P (range X.incl)) :
    ∃ q : Blob X, Surjective q.map ∧ ∀ x : (points (n + 1) A).Field X, mulSupport x.1 ⊆ P →
      (points (n + 1) A).IsCut {q} x := by
  obtain ⟨e, -, -, he⟩ := exists_isIsotopicToId_avoid h.dense_compl_image hP hPX one_pos
  obtain ⟨b, f, hb⟩ := Blob.exists_of_isPart hB h.isPart_proj
  let s : GluingSequence X X := .homeo e.symm
  refine ⟨b.push s.isPart_proj, ?_, fun x hx => ?_⟩
  · rw [Blob.map_push, ← hb]
    exact (EquivLike.surjective e.symm).comp
      ((h.proj_surjective.comp (EquivLike.surjective f)).comp (EquivLike.surjective _))
  · let x' := (points (n + 1) A).map e x
    have hx' : x.1 = x'.1 ∘ e := (points (n + 1) A).restricts_map e x
    obtain ⟨m, hm⟩ := exists_splits_points h (w := x') fun p hp => by_contra fun hp' => by
      rw [← e.apply_symm_apply (h.proj p)] at hp'
      refine he (e.symm (h.proj p)) (hx fun h' => hp' ((congrFun hx' _).symm.trans h')) ?_
      exact ⟨p, hp, (e.apply_symm_apply _).symm⟩
    have hq : (points (n + 1) A).IsCut {b} x' := ⟨B, h, m, hm, fun c hc => by
      obtain rfl := Finset.mem_singleton.1 hc
      obtain ⟨R, j, hj⟩ := Manifold.exists_isSum (X := B) isPL_id injective_id
        (by rw [range_id]; exact isClopen_univ)
      exact hb ▸ PLTopology.hasPart_comp_homeo (.first hj rfl) f⟩
    refine hq.push (h := s) (w := x) ((points (n + 1) A).restricts_map_symm e x) fun c hc => ?_
    exact ⟨b, Finset.mem_singleton_self b, (Finset.mem_singleton.1 hc).symm⟩

namespace LocalRelations

open SystemOfFields SignedTuples StatementNotions.ChainPairing

variable {K : Type w} [CommRing K] {A : Type} [CommRing A] [Algebra K A]
  {U : LocalRelations (points (n + 1) A) K} {J : Ideal A}
  (hU : ∀ (B : Manifold (n + 1)) (hB : B.IsBall) b,
    U.rel B hB b = (J.restrictScalars K).comap (evaluation K A B))
  {X : Manifold (n + 1)} {c : (points (n + 1) A).Field X.boundary}

include hU

/-- A local relation on a blob multiplies the labels outside it. -/
theorem sum_labelProd_replace_mem {q : Blob X} {x : (points (n + 1) A).Field X}
    (hx : (points (n + 1) A).IsCut {q} x) {v : (points (n + 1) A).Field q.ball →₀ K}
    (hv : v ∈ U.relOn q x) :
    (v.sum fun e a => a • labelProd ((points (n + 1) A).replace q e x)) ∈ J := by
  have hq : Minimal (· ∈ ({q} : Finset (Blob X))) q :=
    ⟨Finset.mem_singleton_self q, fun b hb _ => (Finset.mem_singleton.1 hb).ge⟩
  obtain ⟨R, M, i, j, h, m, hij, hi, hm, -⟩ := hx.exists_summand hq
  have key (e) : labelProd ((points (n + 1) A).replace q e x) =
      labelProd e * labelProd ((points (n + 1) A).sumEquiv hij m).2 := by
    obtain ⟨x', m', hm', hie, hb, r, hr, hr'⟩ := exists_change hij hi hm (hx.restricts hq.1)
      (points_eq_of_lt n.lt_succ_self _ ((points (n + 1) A).bd e))
    obtain rfl := (points (n + 1) A).restricts_unique hr ((points (n + 1) A).restricts_right hij m)
    have h1 := (points (n + 1) A).restricts_comp hm'.restricts_proj hie
    rw [replace_eq ⟨R, M, i, j, h, m, m', hij, hi, hm, hm', hb, _, hr, hr'⟩ (hi ▸ h1)]
    exact labelProd_glue h hij h1 ((points (n + 1) A).restricts_comp hm'.restricts_proj hr')
  have hv' : evaluation K A q.ball v ∈ J := (hU ..).le hv
  rw [evaluation, Finsupp.linearCombination_apply] at hv'
  simp only [key, ← smul_mul_assoc]
  rw [← Finsupp.sum_mul]
  exact J.mul_mem_right _ hv'

omit hU in
/-- The product of the labels on a part that covers the manifold. -/
theorem labelProd_eq_of_surjective {q : Blob X} (hq : Surjective q.map)
    {x : (points (n + 1) A).Field X} {e : (points (n + 1) A).Field q.ball}
    (h : (points (n + 1) A).Restricts q.map x e) : labelProd x = labelProd e :=
  labelProd_eq h (fun _ ha _ _ hab => q.isPart_map.eq_of_apply_eq (disjoint_left.1 e.2.2.1 ha) hab)
    (hq.range_eq ▸ subset_univ _)

variable (c) in
/-- **Labelled points in degree zero**: on a manifold that is obtained by gluing a ball to itself,
the product of the labels identifies the homology of degree zero of the blob complex with the
quotient of the algebra of labels by the ideal of the local relations. -/
theorem exists_labelProd_hom {B : Manifold (n + 1)} (hB : B.IsBall) (h : GluingSequence B X) :
    ∃ φ : (U.blobComplex {c}).X 0 →ₗ[K] A, Surjective φ ∧
      (∀ x : (points (n + 1) A).Field X, φ (U.chain {c} .ofIsEmpty x 0) = labelProd x) ∧
        ∀ z, z ∈ LinearMap.range ((U.blobComplex {c}).d 1 0).hom ↔ φ z ∈ J := by
  classical
  let E := LinearEquiv.ofBijective (U.fieldChains c) (U.fieldChains_bijective c)
  let ψ : ({x : (points (n + 1) A).Field X // (points (n + 1) A).bd x = c} →₀ K) →ₗ[K] A :=
    Finsupp.linearCombination K fun x => labelProd x.1
  let φ : (U.blobComplex {c}).X 0 →ₗ[K] A := ψ ∘ₗ E.symm.toLinearMap
  have hφ (u) : φ (U.fieldChains c u) = ψ u := congrArg ψ (E.symm_apply_apply u)
  have hc (x : (points (n + 1) A).Field X) : (points (n + 1) A).bd x = c :=
    points_eq_of_lt n.lt_succ_self _ _
  have hφx (x : (points (n + 1) A).Field X) :
      φ (U.chain {c} .ofIsEmpty x 0) = labelProd x := by
    have h1 : U.fieldChains c (Finsupp.single ⟨x, hc x⟩ 1) = U.chain {c} .ofIsEmpty x 0 :=
      (Finsupp.linearCombination_single ..).trans (one_smul ..)
    rw [← h1, hφ]
    exact (Finsupp.linearCombination_single ..).trans (one_smul ..)
  have hmin (q : Blob X) : Minimal (· ∈ ({q} : Finset (Blob X))) q :=
    ⟨Finset.mem_singleton_self q, fun b hb _ => (Finset.mem_singleton.1 hb).ge⟩
  refine ⟨φ, fun a => ?_, hφx, fun z => ⟨?_, fun hz => ?_⟩⟩
  · obtain ⟨q, hq, hcut⟩ := exists_isCut_points (A := A) hB h finite_empty (empty_disjoint _)
    obtain ⟨e, rfl⟩ := exists_labelProd_eq q.isBall_ball a
    have hx := hcut (noPoints A X le_rfl) (mulSupport_one.subset)
    have hq' := (hx.replace (hmin q) e).restricts (Finset.mem_singleton_self q)
    rw [hx.restrict_replace_self (hmin q) (points_eq_of_lt n.lt_succ_self _ _)] at hq'
    exact ⟨_, (hφx _).trans (labelProd_eq_of_surjective hq hq')⟩
  · rintro ⟨w, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero (J.restrictScalars K)).1 (LinearMap.congr_fun
      (f := (J.restrictScalars K).mkQ ∘ₗ φ ∘ₗ ((U.blobComplex {c}).d 1 0).hom) (g := 0)
      (chains_hom_ext fun B x v hx => (Submodule.Quotient.mk_eq_zero _).2 ?_) w)
    have hB' : entries B = {B 0} := Finset.map_singleton B 0
    refine (congrArg (· ∈ J) ((congrArg φ (d_chain (x := ⟨x, hx.1.2⟩) hx)).trans (hφ _))).mpr ?_
    rw [Finsupp.linearCombination_mapDomain]
    exact sum_labelProd_replace_mem hU (hB' ▸ hx.1.1) (hx.2 _ (hB' ▸ hmin _))
  · obtain ⟨u, rfl⟩ := (U.fieldChains_bijective c).2 z
    rw [hφ] at hz
    obtain rfl | hu := eq_or_ne u 0
    · simp
    obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.2 hu
    obtain ⟨q, hq, hcut⟩ := exists_isCut_points (A := A) hB h
      (u.support.finite_toSet.biUnion fun x _ => x.1.2.1)
      (disjoint_iUnion₂_left.2 fun x _ => x.1.2.2.1)
    replace hcut (x) (hx : x ∈ u.support) : (points (n + 1) A).IsCut {q} x.1 :=
      hcut x.1 (subset_biUnion_of_mem (u := fun x : {x : (points (n + 1) A).Field X //
        (points (n + 1) A).bd x = c} => mulSupport x.1.1) hx)
    let B : Fin 1 ↪ Blob X := ⟨fun _ => q, injective_of_subsingleton _⟩
    have hB' : entries B = {q} := Finset.map_singleton B 0
    let v : ∀ b : Blob X, (points (n + 1) A).Field b.ball →₀ K :=
      update 0 q (u.mapDomain fun x => (points (n + 1) A).restrict q x.1)
    have hv : v q = u.mapDomain fun x => (points (n + 1) A).restrict q x.1 := update_self ..
    have hr (x) (hx : x ∈ u.support) := (hcut x hx).restricts (Finset.mem_singleton_self q)
    refine ⟨U.chain {c} B x₀.1 v, (d_chain ⟨⟨hB' ▸ hcut x₀ hx₀, x₀.2⟩, fun t ht => ?_⟩).trans ?_⟩
    · obtain rfl := Finset.mem_singleton.1 (hB' ▸ ht.1)
      refine (hU ..).ge ?_
      rw [hv]
      show evaluation K A _ _ ∈ J
      rw [evaluation, Finsupp.linearCombination_mapDomain]
      convert hz using 1
      exact Finsupp.sum_congr fun x hx => congrArg _ (labelProd_eq_of_surjective hq (hr x hx)).symm
    · rw [show B 0 = q from rfl, hv, ← Finsupp.mapDomain_comp]
      refine congrArg _ ((Finsupp.mapDomain_congr fun x hx => Subtype.ext ?_).trans
        Finsupp.mapDomain_id)
      have h1 := ((hcut x₀ hx₀).replace (hmin q) ((points (n + 1) A).restrict q x.1)).restricts
        (Finset.mem_singleton_self q)
      rw [(hcut x₀ hx₀).restrict_replace_self (hmin q) (points_eq_of_lt n.lt_succ_self _ _)] at h1
      exact (points (n + 1) A).eq_of_restricts_surjective hq h1 (hr x hx)

/-- **The chain maps of two fields** of labelled points are homotopic if and only if the products of
the labels agree modulo the ideal of the local relations. -/
theorem nonempty_homotopy_ofField_iff {B : Manifold (n + 1)} (hB : B.IsBall)
    (h : GluingSequence B X) {x y : (points (n + 1) A).Field X} :
    Nonempty (Homotopy (U.ofField {c} x) (U.ofField {c} y)) ↔ labelProd x - labelProd y ∈ J := by
  obtain ⟨φ, -, hφ, hd⟩ := exists_labelProd_hom hU c hB h
  rw [← hφ, ← hφ, ← map_sub, ← hd]
  exact nonempty_homotopy_unitHom_iff

end LocalRelations

end PLBlob

end
