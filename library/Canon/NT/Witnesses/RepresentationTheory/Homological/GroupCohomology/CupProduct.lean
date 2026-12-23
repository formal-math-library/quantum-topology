import Canon.RepresentationTheory.Homological.GroupCohomology.CupProduct

universe u

open CategoryTheory MonoidalCategory

namespace NT.Witnesses.RepresentationTheory.Homological.GroupCohomology.CupProduct

variable {R G : Type u} [CommRing R] [Group G] {M N P : Rep.{u} R G}

/-- The cochain cup product `(f ∪ g)(x) = φ(f(x₁..x_r) ⊗ (x₁⋯x_r)·g(x_{r+1}..x_{r+s}))`. -/
noncomputable def cupCochain (φ : M ⊗ N ⟶ P) (r s : ℕ) (f : (Fin r → G) → M)
    (g : (Fin s → G) → N) : (Fin (r + s) → G) → P := fun x =>
  φ.hom (f (fun i => x (Fin.castAdd s i)) ⊗ₜ[R]
    N.ρ (List.ofFn fun i => x (Fin.castAdd s i)).prod (g fun j => x (Fin.natAdd r j)))

/-- The pointwise pairing of `0`-cochains, `(a ∪ b)(()) = φ(a(()) ⊗ b(()))`. -/
noncomputable def pairZero (φ : M ⊗ N ⟶ P) :
    ((Fin 0 → G) → M) →ₗ[R] ((Fin 0 → G) → N) →ₗ[R] ((Fin 0 → G) → P) :=
  LinearMap.mk₂ R (fun a b v => φ.hom (a v ⊗ₜ[R] b v))
    (fun _ _ _ => by ext; simp [TensorProduct.add_tmul])
    (fun _ _ _ => by ext; simp only [Pi.smul_apply]; rw [← TensorProduct.smul_tmul', map_smul])
    (fun _ _ _ => by ext; simp [TensorProduct.tmul_add])
    (fun _ _ _ => by ext; simp [TensorProduct.tmul_smul])

theorem d_zero_apply (a : (Fin 0 → G) → M) (x : Fin 1 → G) :
    (inhomogeneousCochains.d M 0).hom a x = M.ρ (x 0) (a default) - a default := by
  rw [inhomogeneousCochains.d_hom_apply]
  have h : ∀ j : Fin (0 + 1), j.contractNth (fun x1 x2 => x1 * x2) x = default :=
    fun _ => Subsingleton.elim _ _
  rw [Subsingleton.elim (fun i : Fin 0 => x i.succ) default]
  simp [h, sub_eq_add_neg]

/-- A `0`-cochain is a `0`-cocycle iff its value is invariant. -/
theorem d_zero_eq_zero_iff (a : (Fin 0 → G) → M) :
    inhomogeneousCochains.d M 0 a = 0 ↔ ∀ g : G, M.ρ g (a default) = a default := by
  constructor
  · intro h g
    have := congrFun h (fun _ => g)
    rw [d_zero_apply] at this
    exact sub_eq_zero.1 this
  · intro h
    funext x
    rw [d_zero_apply, h, sub_self]
    rfl

theorem d_pairZero (φ : M ⊗ N ⟶ P) (a : (Fin 0 → G) → M) (b : (Fin 0 → G) → N)
    (ha : inhomogeneousCochains.d M 0 a = 0)
    (hb : inhomogeneousCochains.d N 0 b = 0) :
    inhomogeneousCochains.d P 0 (pairZero φ a b) = 0 := by
  rw [d_zero_eq_zero_iff] at ha hb ⊢
  intro g
  simp only [pairZero, LinearMap.mk₂_apply]
  rw [← Rep.hom_comm_apply]
  simp [Representation.tprod_apply, ha g, hb g]

section Tate

variable [Fintype G]

/-- The short complex `X⁻¹ → X⁰ → X¹` of the Tate complex around degree `0`. -/
noncomputable abbrev scZero (X : Rep.{u} R G) : ShortComplex (ModuleCat.{u} R) :=
  (tateComplex X).sc' (-1) 0 1

theorem scZero_g (X : Rep.{u} R G) : (scZero X).g = inhomogeneousCochains.d X 0 :=
  groupCohomology.inhomogeneousCochains.d_def X 0

theorem scZero_f (X : Rep.{u} R G) : (scZero X).f = X.tateNorm := rfl

theorem tateNorm_apply (X : Rep.{u} R G) (c : (Fin 0 → G) →₀ X) (v : Fin 0 → G) :
    X.tateNorm.hom c v = X.ρ.norm (c default) := by
  rw [Rep.tateNorm_eq, Finsupp.unique_single c]
  simp

/-- The cocycles `Z⁰ = ker d` of the Tate complex, concretely. -/
noncomputable abbrev kerZ (X : Rep.{u} R G) : Submodule R ((Fin 0 → G) → X) :=
  LinearMap.ker (scZero X).g.hom

theorem mem_kerZ_iff (X : Rep.{u} R G) (a : (Fin 0 → G) → X) :
    a ∈ kerZ X ↔ ∀ g : G, X.ρ g (a default) = a default := by
  change (scZero X).g.hom a = 0 ↔ _
  rw [scZero_g]
  exact d_zero_eq_zero_iff a

/-- The boundaries `N_G X ⊆ Z⁰`, concretely. -/
noncomputable abbrev bdZ (X : Rep.{u} R G) : Submodule R (kerZ X) :=
  LinearMap.range (scZero X).moduleCatToCycles

theorem mem_bdZ_iff (X : Rep.{u} R G) (a : kerZ X) :
    a ∈ bdZ X ↔ ∃ m : X, X.ρ.norm m = (a : (Fin 0 → G) → X) default := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(show (Fin 0 → G) →₀ X from c) default, ?_⟩
    have := congrArg (fun z : kerZ X => (z : (Fin 0 → G) → X) default) hc
    rw [← this, ← tateNorm_apply]
    rfl
  · rintro ⟨m, hm⟩
    refine ⟨(Finsupp.single default m : (Fin 0 → G) →₀ X), Subtype.ext (funext fun v => ?_)⟩
    change X.tateNorm.hom _ v = _
    rw [tateNorm_apply, Subsingleton.elim v default]
    simpa using hm

/-- The pairing of `0`-cocycles. -/
noncomputable def kerPair (φ : M ⊗ N ⟶ P) : kerZ M →ₗ[R] kerZ N →ₗ[R] kerZ P :=
  LinearMap.mk₂ R (fun a b => ⟨pairZero φ a b, by
      change (scZero P).g.hom _ = 0
      rw [scZero_g]
      refine d_pairZero φ a b ?_ ?_
      · have := a.2; change (scZero M).g.hom _ = 0 at this; rwa [scZero_g] at this
      · have := b.2; change (scZero N).g.hom _ = 0 at this; rwa [scZero_g] at this⟩)
    (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))

theorem norm_pair (φ : M ⊗ N ⟶ P) (m : M) (n : N) (hn : ∀ g : G, N.ρ g n = n) :
    φ.hom (M.ρ.norm m ⊗ₜ[R] n) = P.ρ.norm (φ.hom (m ⊗ₜ[R] n)) := by
  simp only [Representation.norm, LinearMap.sum_apply, TensorProduct.sum_tmul,
    map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Rep.hom_comm_apply]
  simp [Representation.tprod_apply, hn g]

theorem pair_norm (φ : M ⊗ N ⟶ P) (m : M) (n : N) (hm : ∀ g : G, M.ρ g m = m) :
    φ.hom (m ⊗ₜ[R] N.ρ.norm n) = P.ρ.norm (φ.hom (m ⊗ₜ[R] n)) := by
  simp only [Representation.norm, LinearMap.sum_apply, TensorProduct.tmul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Rep.hom_comm_apply]
  simp [Representation.tprod_apply, hm g]

theorem kerPair_apply (φ : M ⊗ N ⟶ P) (a : kerZ M) (b : kerZ N) :
    (kerPair φ a b : (Fin 0 → G) → P) default =
      φ.hom ((a : (Fin 0 → G) → M) default ⊗ₜ[R] (b : (Fin 0 → G) → N) default) := rfl

theorem kerPair_mem_bdZ_left (φ : M ⊗ N ⟶ P) (a : kerZ M) (b : kerZ N) (ha : a ∈ bdZ M) :
    kerPair φ a b ∈ bdZ P := by
  obtain ⟨m, hm⟩ := (mem_bdZ_iff M a).1 ha
  refine (mem_bdZ_iff P _).2 ⟨φ.hom (m ⊗ₜ[R] (b : (Fin 0 → G) → N) default), ?_⟩
  rw [kerPair_apply, ← hm, norm_pair φ m _ ((mem_kerZ_iff N _).1 b.2)]

theorem kerPair_mem_bdZ_right (φ : M ⊗ N ⟶ P) (a : kerZ M) (b : kerZ N) (hb : b ∈ bdZ N) :
    kerPair φ a b ∈ bdZ P := by
  obtain ⟨n, hn⟩ := (mem_bdZ_iff N b).1 hb
  refine (mem_bdZ_iff P _).2 ⟨φ.hom ((a : (Fin 0 → G) → M) default ⊗ₜ[R] n), ?_⟩
  rw [kerPair_apply, ← hn, pair_norm φ _ n ((mem_kerZ_iff M _).1 a.2)]

/-- The pairing `Z⁰/N_G × Z⁰/N_G → Z⁰/N_G` of concrete `Ĥ⁰` groups. -/
noncomputable def cupQ (φ : M ⊗ N ⟶ P) :
    (kerZ M ⧸ bdZ M) →ₗ[R] (kerZ N ⧸ bdZ N) →ₗ[R] (kerZ P ⧸ bdZ P) :=
  (bdZ M).liftQ
    ((bdZ N).liftQ ((kerPair φ).compr₂ (bdZ P).mkQ).flip (fun b hb =>
      LinearMap.mem_ker.2 (LinearMap.ext fun a =>
        (Submodule.Quotient.mk_eq_zero _).2 (kerPair_mem_bdZ_right φ a b hb)))).flip
    (fun a ha => LinearMap.mem_ker.2 (LinearMap.ext fun y =>
      Submodule.Quotient.induction_on _ y fun b =>
        (Submodule.Quotient.mk_eq_zero _).2 (kerPair_mem_bdZ_left φ a b ha)))

theorem cupQ_mk (φ : M ⊗ N ⟶ P) (a : kerZ M) (b : kerZ N) :
    cupQ φ (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (kerPair φ a b) := rfl

/-- `Ĥ⁰(G, X) ≅ Z⁰ / N_G X`, concretely. -/
noncomputable def zeroIso (X : Rep.{u} R G) :
    tateCohomology X 0 ≅ ModuleCat.of R (kerZ X ⧸ bdZ X) :=
  (tateComplex X).homologyIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫
    (scZero X).moduleCatHomologyIso

/-- The cup product `Ĥ⁰(G,M) × Ĥ⁰(G,N) → Ĥ⁰(G,P)` induced by `φ`. -/
noncomputable def cupZeroZero (φ : M ⊗ N ⟶ P) :
    tateCohomology M 0 →ₗ[R] tateCohomology N 0 →ₗ[R] tateCohomology P 0 :=
  ((cupQ φ).compl₂ (zeroIso N).hom.hom ∘ₗ (zeroIso M).hom.hom).compr₂ (zeroIso P).inv.hom

/-- The concrete cocycle underlying a cycle of the Tate complex in degree `0`. -/
noncomputable def cycleZ (X : Rep.{u} R G) (x : (tateComplex X).cycles 0) : kerZ X :=
  (scZero X).moduleCatCyclesIso.hom.hom
    (((tateComplex X).cyclesIsoSc' (-1) 0 1 (by simp) (by simp)).hom.hom x)

theorem cycleZ_coe (X : Rep.{u} R G) (x : (tateComplex X).cycles 0) :
    (cycleZ X x : (Fin 0 → G) → X) = ((tateComplex X).iCycles 0).hom x := by
  have h1 := (scZero X).moduleCatCyclesIso_hom_i
  have h2 := (tateComplex X).cyclesIsoSc'_hom_iCycles (-1) 0 1 (by simp) (by simp)
  have := congrArg (fun f => ModuleCat.Hom.hom f x)
    ((congrArg (fun f => ((tateComplex X).cyclesIsoSc' (-1) 0 1 (by simp) (by simp)).hom ≫ f)
      h1).trans h2)
  exact this

theorem zeroIso_π (X : Rep.{u} R G) (x : (tateComplex X).cycles 0) :
    (zeroIso X).hom.hom (((tateComplex X).homologyπ 0).hom x) =
      Submodule.Quotient.mk (cycleZ X x) := by
  have h1 := (tateComplex X).π_homologyIsoSc'_hom (-1) 0 1 (by simp) (by simp)
  have h2 := (scZero X).π_moduleCatCyclesIso_hom
  have := congrArg (fun f => ModuleCat.Hom.hom f x)
    ((congrArg (fun f => f ≫ (scZero X).moduleCatHomologyIso.hom) h1).trans
      (by rw [Category.assoc, h2]))
  exact this

/-- The `(0,0)` law of `TateCohomology.CupProduct` for `cupZeroZero`. -/
theorem cupZeroZero_spec (φ : M ⊗ N ⟶ P) (x : (tateComplex M).cycles 0)
    (y : (tateComplex N).cycles 0) (z : (tateComplex P).cycles 0)
    (h : ∀ v : Fin 0 → G, ((tateComplex P).iCycles 0).hom z v =
      φ.hom (((tateComplex M).iCycles 0).hom x v ⊗ₜ[R] ((tateComplex N).iCycles 0).hom y v)) :
    cupZeroZero φ (((tateComplex M).homologyπ 0).hom x) (((tateComplex N).homologyπ 0).hom y) =
      ((tateComplex P).homologyπ 0).hom z := by
  apply (zeroIso P).toLinearEquiv.injective
  change (zeroIso P).hom.hom ((zeroIso P).inv.hom _) = _
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  change cupQ φ ((zeroIso M).hom.hom _) ((zeroIso N).hom.hom _) = _
  rw [zeroIso_π, zeroIso_π, cupQ_mk]
  change _ = (zeroIso P).hom.hom (((tateComplex P).homologyπ 0).hom z)
  rw [zeroIso_π]
  congr 1
  refine Subtype.ext (funext fun v => ?_)
  rw [Subsingleton.elim v default]
  rw [kerPair_apply, cycleZ_coe, cycleZ_coe, cycleZ_coe, h]

end Tate

end NT.Witnesses.RepresentationTheory.Homological.GroupCohomology.CupProduct
