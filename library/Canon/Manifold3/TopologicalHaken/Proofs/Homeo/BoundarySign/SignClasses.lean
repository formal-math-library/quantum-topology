/-
The sign of a homeomorphism of listed manifolds, read on each component of the boundary.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.ClassSum
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceProblem

/-!
# The sign on the components

A homeomorphism of listed manifolds restricts to the sides.  It has a sign exactly when on each
component it multiplies the pairing of homomorphisms of the fundamental group by that sign: the
transports of the other components can be chosen trivial, and the pairing is a sum over the
components.

## Main results

* `LowDimensionalTopology.BoundarySign.exists_sideHomeomorph`, `sidePairing_eq_cupPairing`.
* `LowDimensionalTopology.BoundarySign.hasSign_iff_forall_class`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace)
open NormalSurfaces (tetraList)

noncomputable section

namespace LowDimensionalTopology.BoundarySign

/-- A homeomorphism of listed manifolds restricts to the spaces of the sides. -/
theorem exists_sideHomeomorph {c c' : ℕ × List (List ℕ)}
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c))
    (hM' : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c'))
    (h : tetrahedraSpace c ≃ₜ tetrahedraSpace c') :
    ∃ g : tetrahedraSpace (c.1, sideList c) ≃ₜ tetrahedraSpace (c'.1, sideList c'),
      ∀ (p : tetrahedraSpace (c.1, sideList c)) (q : tetrahedraSpace c),
        (q : Fin (c.1 + 1) → ℝ) = (p : Fin (c.1 + 1) → ℝ) →
        (h q : Fin (c'.1 + 1) → ℝ) = g p := by
  have hsub : ∀ {d : ℕ × List (List ℕ)},
      tetrahedraSpace (d.1, sideList d) ⊆ tetrahedraSpace d :=
    fun {d} => tetrahedraSpace_subset (L := sideList d) fun m hm =>
      exists_superset_of_mem_sideList hm
  have hfwd : ∀ {d d' : ℕ × List (List ℕ)},
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) →
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d') →
      ∀ (f : tetrahedraSpace d ≃ₜ tetrahedraSpace d') (p : tetrahedraSpace (d.1, sideList d)),
        (f ⟨p, hsub p.2⟩ : Fin (d'.1 + 1) → ℝ) ∈ tetrahedraSpace (d'.1, sideList d') := by
    intro d d' hd hd' f p
    obtain ⟨b, hb, hbp⟩ := (tetrahedraSpace_sideList hd).subset p.2
    rw [tetrahedraSpace_sideList hd']
    exact ⟨f b, TopManifold.image_boundary (n := 3) f ▸ mem_image_of_mem f hb,
      congrArg Subtype.val (congrArg f (Subtype.ext hbp))⟩
  refine ⟨
    { toFun := fun p => ⟨h ⟨p, hsub p.2⟩, hfwd hM hM' h p⟩
      invFun := fun p => ⟨h.symm ⟨p, hsub p.2⟩, hfwd hM' hM h.symm p⟩
      left_inv := fun p => Subtype.ext (show (h.symm (h ⟨p, hsub p.2⟩) : Fin (c.1 + 1) → ℝ) = p
        from congrArg Subtype.val (h.symm_apply_apply _))
      right_inv := fun p => Subtype.ext (show (h (h.symm ⟨p, hsub p.2⟩) : Fin (c'.1 + 1) → ℝ) = p
        from congrArg Subtype.val (h.apply_symm_apply _))
      continuous_toFun := (continuous_subtype_val.comp
        (h.continuous.comp (continuous_subtype_val.subtype_mk fun p => hsub p.2))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (h.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun p => hsub p.2))).subtype_mk _ },
    fun p q hpq => by
      obtain rfl : q = ⟨p, hsub p.2⟩ := Subtype.ext hpq
      rfl⟩

variable {X : Type} [TopologicalSpace X]

/-- A transport pulled back by a map that is constant on a path is trivial there. -/
theorem toFun_eq_one_of_constant {Y : Type} [TopologicalSpace Y] {G : Type} [Group G]
    (ρ : PathTransport X G) (r : C(Y, X)) {a b : Y} (γ : Path a b) (x₀ : X)
    (h : ∀ t, r (γ t) = x₀) : (ρ.comap r).toFun γ = 1 :=
  (toFun_congr ρ (γ.map r.continuous) (Path.refl x₀) h).trans (ρ.map_refl x₀)

/-- Homomorphisms on loops agree when the transports agree on loops. -/
theorem loopValueHom_eq {A : Type} [CommGroup A] {ρ σ : PathTransport X A} {x : X}
    (h : ∀ γ : Path x x, ρ.toFun γ = σ.toFun γ) : loopValueHom ρ x = loopValueHom σ x :=
  MonoidHom.ext fun p => by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact (loopValueHom_mk ρ γ).trans ((h γ ▸ (loopValueHom_mk σ γ).symm))

/-- Pulling back along a composition takes the values at the mapped paths. -/
theorem toFun_comap_comp {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {G : Type}
    [Group G] (ρ : PathTransport X G) (r : C(Y, X)) (f : C(Z, Y)) {a b : Z} (γ : Path a b) :
    (ρ.comap (r.comp f)).toFun γ = (ρ.comap r).toFun (γ.map f.continuous) := rfl

variable {x y : PieceInput}

/-- A transport pulled back by a retraction onto a class has no values at the other classes. -/
theorem edgeValue_comap_eq_zero (hS : IsSignedSurface x.1.1 (tetraList x.1) x.2.1 (sideList x.1))
    {v : ℕ} (hv : SameMember x.sides v v) (ρ : PathTransport X (Multiplicative ℤ))
    (r : C(tetrahedraSpace x.sides, X)) (x₀ : X)
    (hr : ∀ p, ¬ Joined (labelVertex hv) p → r p = x₀) {u : List ℕ} (hu : u ∈ sideList x.1)
    (hul : u ∉ classList x.1.1 (sideList x.1) v) :
    x.edgeValue (ρ.comap r) (u.getD 0 0) (u.getD 1 0) = 0 := by
  rw [PieceInput.edgeValue]
  split_ifs with hab
  · refine (congrArg Multiplicative.toAdd (toFun_eq_one_of_constant ρ r _ x₀ fun t =>
      hr _ fun ht => hul ?_)).trans toAdd_one
    have h1 : Joined (labelVertex hab.left) (stepPath hab t) :=
      ⟨((stepPath hab).subpath 0 t).cast (stepPath hab).source.symm rfl⟩
    exact mem_classList.2 ⟨hu, _, getD_mem (hS.sorted u hu).2.1 0,
      (joined_iff_exists_walk hv hab.left).1 (ht.trans h1.symm)⟩
  · rfl

/-- The pairing of transports without values at the other classes is that of one class. -/
theorem sidePairing_eq_cupPairing (hS : IsSignedSurface x.1.1 (tetraList x.1) x.2.1 (sideList x.1))
    {v : ℕ} (hv : SameMember x.sides v v) {x₀ : classSpace x.1.1 (sideList x.1) v}
    (q : ∀ a, Path x₀ a) (σ τ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ))
    (h0 : ∀ u ∈ sideList x.1, u ∉ classList x.1.1 (sideList x.1) v →
      x.edgeValue σ (u.getD 0 0) (u.getD 1 0) = 0) :
    x.sidePairing σ τ = cupPairing (tetraList x.1) x.2.1 (sideList x.1) (classLabel q)
      (loopValueHom (σ.comap (classInclusion x.1.1 (sideList x.1) v)) x₀)
      (loopValueHom (τ.comap (classInclusion x.1.1 (sideList x.1) v)) x₀) := by
  classical
  rw [PieceInput.sidePairing, pairing_eq_sum hS.bounds,
    ← Finset.sum_subset (s₁ := (classList x.1.1 (sideList x.1) v).toFinset)
      (fun u hu => List.mem_toFinset.2 (mem_classList.1 (List.mem_toFinset.1 hu)).1)
      (fun u hu hul => by
        simp only [cupValue, h0 u (List.mem_toFinset.1 hu) fun h => hul (List.mem_toFinset.2 h),
          zero_mul, mul_zero])]
  exact sum_classList_eq_cupPairing hS hv q σ τ _ _
    (fun a b hab => by rw [PieceInput.edgeValue, dif_pos hab])
    fun a b hab => by rw [PieceInput.edgeValue, dif_pos hab]

/-- **The sign is the sign on each component.** -/
theorem hasSign_iff_forall_class
    (hS : IsSignedSurface x.1.1 (tetraList x.1) x.2.1 (sideList x.1))
    (hS' : IsSignedSurface y.1.1 (tetraList y.1) y.2.1 (sideList y.1))
    (h : x.space ≃ₜ y.space) (g : tetrahedraSpace x.sides ≃ₜ tetrahedraSpace y.sides)
    (hg : ∀ (p : tetrahedraSpace x.sides) (q : x.space),
      (q : Fin (x.1.1 + 1) → ℝ) = (p : Fin (x.1.1 + 1) → ℝ) →
        (h q : Fin (y.1.1 + 1) → ℝ) = g p) (e : Bool) :
    HasSign x y h e ↔ ∀ (v v' : ℕ), SameMember x.sides v v → SameMember y.sides v' v' →
      ∀ k : classSpace x.1.1 (sideList x.1) v ≃ₜ classSpace y.1.1 (sideList y.1) v',
        (∀ p, classInclusion y.1.1 (sideList y.1) v' (k p) =
          g (classInclusion x.1.1 (sideList x.1) v p)) →
        ∀ x₀ (q : ∀ a, Path x₀ a) (q' : ∀ a, Path (k x₀) a)
          (c c' : FundamentalGroup (classSpace y.1.1 (sideList y.1) v') (k x₀) →*
            Multiplicative ℤ),
          cupPairing (tetraList x.1) x.2.1 (sideList x.1) (classLabel q)
              (c.comp (FundamentalGroup.map (k : C(classSpace x.1.1 (sideList x.1) v,
                classSpace y.1.1 (sideList y.1) v')) x₀))
              (c'.comp (FundamentalGroup.map (k : C(classSpace x.1.1 (sideList x.1) v,
                classSpace y.1.1 (sideList y.1) v')) x₀)) =
            signOf e * cupPairing (tetraList y.1) y.2.1 (sideList y.1) (classLabel q') c c' := by
  classical
  have hsub : tetrahedraSpace x.sides ⊆ tetrahedraSpace x.1 :=
    tetrahedraSpace_subset (L := sideList x.1) fun m hm => exists_superset_of_mem_sideList hm
  have hval : ∀ (z : PieceInput) (σ : PathTransport (tetrahedraSpace z.sides) (Multiplicative ℤ))
      (a b : ℕ) (hab : SameMember z.sides a b),
      (σ.toFun (stepPath hab)).toAdd = z.edgeValue σ a b :=
    fun z σ a b hab => by rw [PieceInput.edgeValue, dif_pos hab]
  constructor
  · intro H v v' hv hv' k hk x₀ q q' c c'
    obtain ⟨r, hr, hr0⟩ := exists_classRetraction hS' hv' (k x₀)
    let gC : C(tetrahedraSpace x.sides, tetrahedraSpace y.sides) := ⟨g, g.continuous⟩
    let σ' := fun c : FundamentalGroup _ (k x₀) →* Multiplicative ℤ =>
      ((closedUpTransport q').map c).comap r
    let σ := fun c : FundamentalGroup _ (k x₀) →* Multiplicative ℤ =>
      ((closedUpTransport q').map c).comap (r.comp gC)
    have hH := H gC (fun p z hz => hg p z hz) (σ c) (σ c') (σ' c) (σ' c')
      (toFun_comap_comp _ r gC) (toFun_comap_comp _ r gC)
    have hvL : SameMember (x.1.1, classList x.1.1 (sideList x.1) v) v v :=
      sameMember_classList hv ⟨[v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩
    have hj : Joined (labelVertex hv') (g (labelVertex hv)) := by
      have h := (mem_classSpace_iff hS' hv'
        (classInclusion y.1.1 (sideList y.1) v' (k (labelVertex hvL)))).1 (k (labelVertex hvL)).2
      rw [hk] at h
      exact h
    -- off the two classes the transports vanish
    have hr0' : ∀ p, ¬ Joined (labelVertex hv) p → r.comp gC p = k x₀ := fun p hp =>
      hr0 (g p) fun ht => hp (by
        have h := (hj.symm.trans ht).map g.symm.continuous
        rwa [g.symm_apply_apply, g.symm_apply_apply] at h)
    rw [sidePairing_eq_cupPairing hS hv q (σ c) (σ c') fun u hu hul =>
        edgeValue_comap_eq_zero hS hv _ _ (k x₀) hr0' hu hul,
      sidePairing_eq_cupPairing hS' hv' q' (σ' c) (σ' c') fun u hu hul =>
        edgeValue_comap_eq_zero hS' hv' _ _ (k x₀) hr0 hu hul] at hH
    have hc' : ∀ c, loopValueHom ((σ' c).comap (classInclusion y.1.1 (sideList y.1) v')) (k x₀) =
        c := fun c => (loopValueHom_eq (σ := (closedUpTransport q').map c) fun γ =>
      toFun_congr ((closedUpTransport q').map c)
        ((γ.map (classInclusion _ _ _).continuous).map r.continuous) γ fun t => hr (γ t)).trans
      (loopValueHom_map_closedUpTransport q' c)
    have hc : ∀ c, loopValueHom ((σ c).comap (classInclusion x.1.1 (sideList x.1) v)) x₀ =
        c.comp (FundamentalGroup.map (k : C(classSpace x.1.1 (sideList x.1) v,
          classSpace y.1.1 (sideList y.1) v')) x₀) := fun c => MonoidHom.ext fun p => by
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      refine (loopValueHom_mk _ γ).trans ?_
      refine Eq.trans ?_ (DFunLike.congr_fun (loopValueHom_map_closedUpTransport q' c)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map k.continuous))))
      rw [loopValueHom_mk]
      refine congrArg (·⁻¹) (toFun_congr ((closedUpTransport q').map c) _ _ fun t => ?_)
      show r (g (classInclusion x.1.1 (sideList x.1) v (γ t))) = k (γ t)
      rw [← hk, hr]
    rwa [hc, hc, hc', hc'] at hH
  · intro H g' hg' σ τ σ' τ' hσ hτ
    have hgg : ∀ p, g' p = g p := fun p => Subtype.ext
      ((hg' p ⟨p, hsub p.2⟩ rfl).symm.trans (hg p ⟨p, hsub p.2⟩ rfl))
    obtain ⟨n, rep, hmem, hrepw, hrep⟩ := exists_classReps x.sides (sideList x.1)
    obtain ⟨n', rep', hmem', hrepw', hrep'⟩ := exists_classReps y.sides (sideList y.1)
    choose π hπ hπu using fun j => hrep' (g (labelVertex (hmem j)))
    have hbij : Function.Bijective π := by
      refine ⟨fun i j hij => ?_, fun j' => ?_⟩
      · have h1 := ((hij ▸ hπ i : Joined (labelVertex (hmem' (π j))) _).symm.trans
          (hπ j)).map g.symm.continuous
        rw [g.symm_apply_apply, g.symm_apply_apply] at h1
        exact (hrep (labelVertex (hmem j))).unique h1 (Joined.refl _)
      · obtain ⟨j, hj, -⟩ := hrep (g.symm (labelVertex (hmem' j')))
        refine ⟨j, (hπu j j' ?_).symm⟩
        have h1 := hj.symm.map g.continuous
        rwa [g.apply_symm_apply] at h1
    rw [PieceInput.sidePairing, PieceInput.sidePairing, pairing_eq_sum hS.bounds,
      pairing_eq_sum hS'.bounds, sum_eq_sum_classes hS rep hrepw,
      sum_eq_sum_classes hS' rep' hrepw', Finset.mul_sum]
    refine Fintype.sum_bijective π hbij _ _ fun j => ?_
    obtain ⟨k, hk⟩ := exists_classHomeomorph hS hS' g (hmem j) (hmem' (π j)) (hπ j)
    obtain ⟨hpc, -⟩ := exists_isOrientation_classChain hS (hmem j)
    obtain ⟨hpc', -⟩ := exists_isOrientation_classChain hS' (hmem' (π j))
    have hvL : SameMember (x.1.1, classList x.1.1 (sideList x.1) (rep j)) (rep j) (rep j) :=
      sameMember_classList (hmem j) ⟨[rep j], isWalk_singleton.2 ⟨rfl, rfl, hmem j⟩⟩
    let x₀ : classSpace x.1.1 (sideList x.1) (rep j) := labelVertex hvL
    let q : ∀ a, Path x₀ a := fun a => PathConnectedSpace.somePath x₀ a
    let q' : ∀ a, Path (k x₀) a := fun a => PathConnectedSpace.somePath (k x₀) a
    rw [sum_classList_eq_cupPairing hS (hmem j) q σ τ _ _ (hval x _) (hval x _),
      sum_classList_eq_cupPairing hS' (hmem' (π j)) q' σ' τ' _ _ (hval y _) (hval y _),
      ← H (rep j) (rep' (π j)) (hmem j) (hmem' (π j)) k hk x₀ q q']
    have hkey : ∀ (ρ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ))
        (ρ' : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ)),
        (∀ {a b} (γ : Path a b), ρ.toFun γ = ρ'.toFun (γ.map g'.continuous)) →
        loopValueHom (ρ.comap (classInclusion x.1.1 (sideList x.1) (rep j))) x₀ =
          (loopValueHom (ρ'.comap (classInclusion y.1.1 (sideList y.1) (rep' (π j)))) (k x₀)).comp
            (FundamentalGroup.map (k : C(classSpace x.1.1 (sideList x.1) (rep j),
              classSpace y.1.1 (sideList y.1) (rep' (π j)))) x₀) := fun ρ ρ' hρ =>
        MonoidHom.ext fun p => by
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      refine (loopValueHom_mk _ γ).trans (Eq.trans ?_ (loopValueHom_mk
        (ρ'.comap (classInclusion y.1.1 (sideList y.1) (rep' (π j)))) (γ.map k.continuous)).symm)
      refine congrArg (·⁻¹) ((hρ _).trans (toFun_congr ρ' _ _ fun t => ?_))
      exact (hgg _).trans (hk _).symm
    rw [hkey σ σ' hσ, hkey τ τ' hτ]

end LowDimensionalTopology.BoundarySign
