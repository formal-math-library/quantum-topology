import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Topology.Sheaves.LocalSystem.TransportNatural
import Canon.Topology.Sheaves.LocalSystem.Monodromy

/-!
# The sheaf of a representation of the fundamental group

On a path connected, locally path connected and semilocally simply connected space, the sheaf of a
representation of the fundamental group is locally constant, and its monodromy is the given
representation.

A section of this sheaf has a value on every class of paths from the base point to a point of its
domain. So has a germ, and a germ is known when one of its values is known.

## Main results

* `Representation.isLocallyConstant_localSystemSheaf`
* `Representation.exists_localSystemSheaf_equiv`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace Representation

variable {k : Type u} [CommRing k] {X : TopCat.{u}} {x : X} {V : Type u} [AddCommGroup V] [Module k V]
  (σ : Representation k (FundamentalGroup X x) V)

/-- The values of the germs at `y` on the classes of paths that end in `y`. -/
def localSystemValues (y : X) :
    σ.localSystemSheaf.presheaf.stalk y ⟶ ModuleCat.of k (Path.Homotopic.Quotient x y → V) :=
  colimit.desc ((OpenNhds.inclusion y).op ⋙ σ.localSystemPresheaf)
    { pt := ModuleCat.of k (Path.Homotopic.Quotient x y → V)
      ι :=
        { app U := ModuleCat.ofHom
            { toFun := fun s : σ.localSystemSections U.unop.1 ↦ s.1 ⟨y, U.unop.2⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          naturality _ _ _ := rfl } }

/-- The values of the germ of a section are the values of the section. -/
theorem localSystemValues_germ {y : X} {U : Opens X} (hy : y ∈ U) (s : σ.localSystemSections U) :
    (σ.localSystemValues y).hom ((σ.localSystemSheaf.presheaf.germ U y hy).hom s) = s.1 ⟨y, hy⟩ :=
  congrArg (fun f ↦ ModuleCat.Hom.hom f s) (colimit.ι_desc
    (F := (OpenNhds.inclusion y).op ⋙ σ.localSystemPresheaf) _ (op (⟨U, hy⟩ : OpenNhds y)))

/-- A germ is zero when one of its values is zero. -/
theorem eq_zero_of_localSystemValues_eq_zero [LocallyPathConnectedSpace X] {y : X}
    {γ : Path.Homotopic.Quotient x y} {a : σ.localSystemSheaf.presheaf.stalk y}
    (ha : (σ.localSystemValues y).hom a γ = 0) : a = 0 := by
  obtain ⟨U, hy, s, rfl⟩ := σ.localSystemSheaf.presheaf.exists_germ_eq a
  obtain ⟨W, hW, hWU, h⟩ := s.2.2 ⟨y, hy⟩
  have ha' : s.1 ⟨y, hy⟩ γ = 0 := (congrFun (σ.localSystemValues_germ hy s) γ).symm.trans ha
  let N : Opens X := ⟨pathComponentIn W y, W.isOpen.pathComponentIn y⟩
  have hN : N ≤ U := fun z hz ↦ hWU (pathComponentIn_subset hz)
  have hs : σ.localSystemSheaf.presheaf.map (homOfLE hN).op s = 0 := by
    refine Subtype.ext (funext fun z ↦ funext fun δ ↦ ?_)
    have hz : JoinedIn (W : Set X) y z.1 := z.2
    obtain ⟨β, hβ⟩ := hz
    have e : (δ.trans (γ.trans (.mk β)).symm).trans (γ.trans (.mk β)) = δ := by
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    have h₁ := s.2.1 ⟨z, hN z.2⟩ (FundamentalGroup.fromPath (δ.trans (γ.trans (.mk β)).symm))
      (γ.trans (.mk β))
    rw [h ⟨y, hy⟩ ⟨z, hN z.2⟩ β hβ γ, ha', map_zero] at h₁
    exact (congrArg (s.1 ⟨z, hN z.2⟩) e.symm).trans h₁
  rw [← σ.localSystemSheaf.presheaf.germ_res_apply (homOfLE hN) y (mem_pathComponentIn_self hW) s,
    hs, map_zero]

/-- Over an open set that is path connected and relatively simply connected, every vector is the
value at a given point of a section that is invariant along the paths in this set. -/
theorem exists_localSystemSections_eq {W : Opens X} (hW : IsPathConnected (W : Set X))
    (hW' : IsRelSimplyConnected (W : Set X)) {z : X} (hz : z ∈ W)
    (γ : Path.Homotopic.Quotient x z) :
    ∃ s : V →ₗ[k] σ.localSystemSections W, (∀ v, (s v).1 ⟨z, hz⟩ γ = v) ∧
      ∀ (y y' : W) (β : Path y.1 y'.1), (∀ t, β t ∈ W) → ∀ v δ,
        (s v).1 y' (δ.trans (.mk β)) = (s v).1 y δ := by
  let β (y : W) : Path y.1 z := (hW.joinedIn y.1 y.2 z hz).somePath
  have hβ (y : W) (t : unitInterval) : β y t ∈ W := (hW.joinedIn y.1 y.2 z hz).somePath_mem t
  let f (y : W) (δ : Path.Homotopic.Quotient x y.1) : V →ₗ[k] V :=
    σ (FundamentalGroup.fromPath (δ.trans ((Path.Homotopic.Quotient.mk (β y)).trans γ.symm)))⁻¹
  have hf (y y' : W) (δ : Path y.1 y'.1) (hδ : ∀ t, δ t ∈ W) (ε : Path.Homotopic.Quotient x y.1) :
      f y' (ε.trans (.mk δ)) = f y ε := by
    have e : (Path.Homotopic.Quotient.mk δ).trans (.mk (β y')) = .mk (β y) :=
      Path.Homotopic.Quotient.eq.2 (hW' _ _ (fun t ↦ by
        rw [Path.trans_apply]
        split <;> simp [hβ, hδ]) (hβ y))
    dsimp only [f]
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (.mk δ), e]
  refine ⟨{ toFun v := ⟨fun y δ ↦ f y δ v, fun y g δ ↦ ?_, fun y ↦
              ⟨W, y.2, le_rfl, fun y₁ y₂ δ hδ ε ↦ LinearMap.congr_fun (hf y₁ y₂ δ hδ ε) v⟩⟩
            map_add' v w := Subtype.ext (funext fun y ↦ funext fun δ ↦ map_add (f y δ) v w)
            map_smul' c v := Subtype.ext (funext fun y ↦ funext fun δ ↦ map_smul (f y δ) c v) },
    fun v ↦ ?_, fun y y' δ hδ v ε ↦ LinearMap.congr_fun (hf y y' δ hδ ε) v⟩
  · have e : FundamentalGroup.fromPath
        ((g.toPath.trans δ).trans ((Path.Homotopic.Quotient.mk (β y)).trans γ.symm)) =
        FundamentalGroup.fromPath
          (δ.trans ((Path.Homotopic.Quotient.mk (β y)).trans γ.symm)) * g :=
      Path.Homotopic.Quotient.trans_assoc _ _ _
    change σ _ v = σ g⁻¹ (σ _ v)
    rw [e, mul_inv_rev, map_mul, Module.End.mul_apply]
  · have e : Path.Homotopic.Quotient.mk (β ⟨z, hz⟩) = .refl z :=
      Path.Homotopic.Quotient.eq.2 (hW' _ _ (hβ _) fun _ ↦ hz)
    change σ (FundamentalGroup.fromPath (γ.trans (_ : Path.Homotopic.Quotient z x)))⁻¹ v = v
    rw [e, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
    change σ (1 : FundamentalGroup X x)⁻¹ v = v
    rw [inv_one, map_one, Module.End.one_apply]

/-- Over an open set that is path connected and relatively simply connected, the sheaf of a
representation has a frame whose sections are invariant along the paths in this set. -/
theorem exists_frame_localSystemSheaf [LocallyPathConnectedSpace X] {W : Opens X}
    (hW : IsPathConnected (W : Set X)) (hW' : IsRelSimplyConnected (W : Set X)) {z : X} (hz : z ∈ W)
    (γ : Path.Homotopic.Quotient x z) :
    ∃ φ : TopCat.Sheaf.Frame σ.localSystemSheaf W, ∀ {y y' : X} (hy : y ∈ W) (hy' : y' ∈ W)
      (β : Path y y'), (∀ t, β t ∈ W) → ∀ v δ,
        (σ.localSystemValues y').hom (φ.equiv y' hy' v) (δ.trans (.mk β)) =
          (σ.localSystemValues y).hom (φ.equiv y hy v) δ := by
  obtain ⟨s, hs, hs'⟩ := σ.exists_localSystemSections_eq hW hW' hz γ
  refine ⟨⟨ModuleCat.of k V, ModuleCat.ofHom s, fun y hy ↦
    (ConcreteCategory.isIso_iff_bijective _).2 ?_⟩, fun {y y'} hy hy' β hβ v δ ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := hW.joinedIn z hz y hy
    have h (v : V) : (σ.localSystemValues y).hom
        ((σ.localSystemSheaf.presheaf.germ W y hy).hom (s v)) (γ.trans (.mk β)) = v := by
      rw [σ.localSystemValues_germ hy (s v), hs' ⟨z, hz⟩ ⟨y, hy⟩ β hβ, hs]
    refine ⟨Function.LeftInverse.injective
      (g := fun a ↦ (σ.localSystemValues y).hom a (γ.trans (.mk β))) h, fun a ↦
        ⟨(σ.localSystemValues y).hom a (γ.trans (.mk β)), sub_eq_zero.1
          (σ.eq_zero_of_localSystemValues_eq_zero (γ := γ.trans (.mk β)) ?_)⟩⟩
    rw [map_sub]
    exact sub_eq_zero.2 (h _)
  · exact (congrFun (σ.localSystemValues_germ hy' (s v)) _).trans
      ((hs' ⟨y, hy⟩ ⟨y', hy'⟩ β hβ v δ).trans (congrFun (σ.localSystemValues_germ hy (s v)) δ).symm)

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **The sheaf of a representation is locally constant.** -/
theorem isLocallyConstant_localSystemSheaf (hX : SemilocallySimplyConnected X) :
    σ.localSystemSheaf.IsLocallyConstant := fun z ↦ by
  obtain ⟨W, hW, hz, -, hc, hs⟩ := hX.exists_isOpen_isPathConnected (x := z) Filter.univ_mem
  obtain ⟨φ, -⟩ := σ.exists_frame_localSystemSheaf (W := ⟨W, hW⟩) hc hs hz
    (.mk (PathConnectedSpace.somePath x z))
  exact ⟨⟨W, hW⟩, hz, TopCat.Sheaf.isConstant_of_frame φ⟩

/-- Parallel transport along `p` changes the paths on which a germ has its values by `p`. -/
theorem localSystemValues_map (hX : SemilocallySimplyConnected X)
    (T : σ.localSystemSheaf.Transport) {y z : X} (p : Path.Homotopic.Quotient y z)
    (a : σ.localSystemSheaf.presheaf.stalk y) (γ : Path.Homotopic.Quotient x z) :
    (σ.localSystemValues z).hom (T.map p a) γ = (σ.localSystemValues y).hom a (γ.trans p.symm) := by
  let G : FundamentalGroupoid X ⥤ ModuleCat.{u} k :=
    { obj y := ModuleCat.of k (Path.Homotopic.Quotient x y.as → V)
      map p := ModuleCat.ofHom
        (LinearMap.funLeft k V fun γ ↦ γ.trans (Path.Homotopic.Quotient.symm p))
      map_id y := ModuleCat.hom_ext (LinearMap.ext fun h ↦ funext fun γ ↦
        congrArg h ((congrArg γ.trans (congrArg _ Path.refl_symm)).trans γ.trans_refl))
      map_comp p q := by
        induction p using Quotient.inductionOn with | h p => ?_
        induction q using Quotient.inductionOn with | h q => ?_
        refine ModuleCat.hom_ext (LinearMap.ext fun h ↦ funext fun γ ↦
          congrArg h ((congrArg γ.trans (congrArg _ (Path.trans_symm p q))).trans ?_))
        exact (Path.Homotopic.Quotient.trans_assoc γ (.mk q.symm) (.mk p.symm)).symm }
  have h := FundamentalGroupoid.naturality_of_local T.functor G (fun y ↦ σ.localSystemValues y)
    (fun y ↦ ?_) (p := ⟨y⟩) (q := ⟨z⟩) p
  · exact congrFun (congrArg (fun g ↦ ModuleCat.Hom.hom g a) h) γ
  · obtain ⟨W, hW, hy, -, hc, hs⟩ := hX.exists_isOpen_isPathConnected (x := y) Filter.univ_mem
    obtain ⟨φ, hφ⟩ := σ.exists_frame_localSystemSheaf (W := ⟨W, hW⟩) hc hs hy
      (.mk (PathConnectedSpace.somePath x y))
    refine ⟨W, hW.mem_nhds hy, fun {y z} β hβ ↦
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ funext fun δ ↦ ?_)⟩
    have hy : y ∈ W := by simpa using hβ 0
    have hz : z ∈ W := by simpa using hβ 1
    obtain ⟨a, rfl⟩ := (φ.equiv y hy).surjective s
    have h₁ := T.map_germ ⟨W, hW⟩ (φ.sec a) hy hz β hβ
    have h₂ := hφ hy hz β hβ a (δ.trans (Path.Homotopic.Quotient.mk β).symm)
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h₂
    exact (congrArg (fun b ↦ (σ.localSystemValues z).hom b δ) h₁).trans h₂

/-- **A representation is the monodromy of its sheaf.** -/
theorem exists_localSystemSheaf_equiv (hX : SemilocallySimplyConnected X)
    (T : σ.localSystemSheaf.Transport) :
    ∃ e : σ.localSystemSheaf.presheaf.stalk x ≃ₗ[k] V,
      ∀ g a, e (T.monodromy x g a) = σ g (e a) := by
  let L : σ.localSystemSheaf.presheaf.stalk x →ₗ[k] V :=
    LinearMap.proj (.refl x) ∘ₗ (σ.localSystemValues x).hom
  have hL : Function.Bijective L := by
    obtain ⟨W, hW, hx, -, hc, hs⟩ := hX.exists_isOpen_isPathConnected (x := x) Filter.univ_mem
    obtain ⟨s, hs, -⟩ := σ.exists_localSystemSections_eq (W := ⟨W, hW⟩) hc hs hx (.refl x)
    exact ⟨(injective_iff_map_eq_zero L).2 fun a ↦ σ.eq_zero_of_localSystemValues_eq_zero, fun v ↦
      ⟨(σ.localSystemSheaf.presheaf.germ ⟨W, hW⟩ x hx).hom (s v),
        (congrFun (σ.localSystemValues_germ (U := ⟨W, hW⟩) hx (s v)) _).trans (hs v)⟩⟩
  refine ⟨LinearEquiv.ofBijective L hL, fun g a ↦ ?_⟩
  have h := σ.localSystemValues_map hX T g.toPath a (.refl x)
  obtain ⟨U, hx, s, rfl⟩ := σ.localSystemSheaf.presheaf.exists_germ_eq a
  have h₁ (γ) := congrFun (σ.localSystemValues_germ hx s) γ
  have e : (Path.Homotopic.Quotient.refl x).trans g.toPath.symm = g⁻¹.toPath.trans (.refl x) :=
    (Path.Homotopic.Quotient.refl_trans _).trans (Path.Homotopic.Quotient.trans_refl _).symm
  rw [e, h₁, s.2.1 ⟨x, hx⟩ g⁻¹ (.refl x), inv_inv, ← h₁] at h
  exact h

end Representation
