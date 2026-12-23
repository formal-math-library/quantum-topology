/-
Finite presentation of the vertex groups of a graph of groups.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Lifted
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.VertexGenerated
import Canon.Lemmas.LowDimensionalTopology.Presentation.Finite
import Canon.Lemmas.GroupTheory.NotFinitelyPresented

/-!
# Finite presentation of the vertex groups

In a finite graph of groups with finitely presented group and finitely presented subgroups at
its darts, free groups onto the vertex groups with finitely many relations lift the subgroups
at the darts.  Finitely many elements of the kernels at the vertices normally generate the kernel
of the lifted graph over the graph, and dividing by them leaves vertex groups that embed below.
So the vertex groups are finitely presented.

## Main results

* `LowDimensionalTopology.GraphGroup.isFinitelyPresented_grp`.
* `LowDimensionalTopology.GraphGroup.exists_listed_grp`: the same for listed presentations.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

universe u

variable {K : Type u} [_root_.Group K] {V D : Type} {Γ : GraphGroup K V D}

/-- A finitely presented group is finitely generated. -/
theorem fg_of_isFinitelyPresented {G : Type*} [_root_.Group G]
    (h : _root_.Group.IsFinitelyPresented G) : _root_.Group.FG G := by
  obtain ⟨n, φ, hφ, -⟩ := h.out
  exact _root_.Group.fg_of_surjective hφ

namespace VertexLift

variable {L : V → Type u} [∀ v, _root_.Group (L v)] (P : VertexLift Γ L)

/-- The group of a finite lift with finitely generated groups is finitely generated. -/
theorem fg_group [Finite V] [Finite D] (hL : ∀ v, _root_.Group.FG (L v)) :
    _root_.Group.FG P.graph.Group := by
  choose S hS using fun v => _root_.Group.fg_iff.1 (hL v)
  let W : Set P.graph.Group := Set.range P.graph.dart ∪ ⋃ v, P.vertexHom v '' S v
  refine _root_.Group.fg_iff.2 ⟨W, eq_top_iff.2 fun g _ => ?_, (Set.finite_range _).union
    (Set.finite_iUnion fun v => (hS v).2.image _)⟩
  refine P.graph.generated_by _ (fun v a => ?_)
      (fun d => Subgroup.subset_closure (Or.inl ⟨d, rfl⟩)) g
  rw [P.vert_eq_vertexHom]
  refine Subgroup.closure_mono (Set.subset_union_of_subset_right
    (Set.subset_iUnion (fun v => P.vertexHom v '' S v) v) _) ?_
  rw [← MonoidHom.map_closure, (hS v).1]
  exact ⟨_, trivial, rfl⟩

/-- **Finitely many elements normally generate the kernels at the vertices** of a lift with
finitely generated groups over a graph with finitely presented group. -/
theorem isFinitelyNormallyGenerated_ker_proj [Finite V] [Finite D]
    [_root_.Group.IsFinitelyPresented Γ.Group] (hL : ∀ v, _root_.Group.FG (L v))
    (hsurj : ∀ v, Function.Surjective (P.proj v)) (v : V) :
    (P.proj v).ker.IsFinitelyNormallyGenerated := by
  classical
  obtain ⟨π, hv, hd⟩ := P.exists_toBase
  have hπ : Function.Surjective π := fun g =>
    Γ.generated_by π.range (fun v a => by
      obtain ⟨x, rfl⟩ := hsurj v a
      exact ⟨_, hv v x⟩) (fun d => ⟨_, hd d⟩) g
  -- finitely many elements normally generate the kernel over the graph
  have := P.fg_group hL
  obtain ⟨n, ψ, hψ⟩ : ∃ (n : ℕ) (ψ : FreeGroup (Fin n) →* P.graph.Group),
      Function.Surjective ψ := by
    obtain ⟨S, hS, hSfin⟩ := _root_.Group.fg_iff.1 this
    have : Finite S := hSfin
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
    refine ⟨n, FreeGroup.lift fun i => (e.symm i).1, MonoidHom.range_eq_top.1 ?_⟩
    rw [FreeGroup.range_lift_eq_closure, ← hS]
    exact congrArg _ ((e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe)
  obtain ⟨U, hUfin, hU⟩ := (MonoidHom.isFinitelyNormallyGenerated_ker (π.comp ψ)
    (hπ.comp hψ)).map hψ
  have hUker : Subgroup.normalClosure U = π.ker := by
    rw [hU]
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hy
    · obtain ⟨y, rfl⟩ := hψ x
      exact ⟨y, hx, rfl⟩
  -- each of them needs finitely many elements of the kernels at the vertices
  let img : Set (Σ v, (P.proj v).ker) → Subgroup P.graph.Group := fun T =>
    Subgroup.normalClosure ((fun y => P.vertexHom y.1 y.2) '' T)
  have himg : ∀ T T', T ⊆ T' → img T ≤ img T' := fun T T' h =>
    Subgroup.normalClosure_mono (Set.image_mono h)
  have hfin : ∀ x ∈ π.ker, ∃ T : Finset (Σ v, (P.proj v).ker), x ∈ img T := by
    let M : Subgroup P.graph.Group :=
      { carrier := {x | ∃ T : Finset (Σ v, (P.proj v).ker), x ∈ img T}
        mul_mem' := by
          rintro a b ⟨T, ha⟩ ⟨T', hb⟩
          exact ⟨T ∪ T', mul_mem (himg _ _ (by simp) ha) (himg _ _ (by simp) hb)⟩
        one_mem' := ⟨∅, one_mem _⟩
        inv_mem' := fun ⟨T, h⟩ => ⟨T, inv_mem h⟩ }
    have hM : M.Normal :=
      ⟨fun x ⟨T, hx⟩ g => ⟨T, Subgroup.normalClosure_normal.conj_mem x hx g⟩⟩
    intro x hx
    refine (Subgroup.normalClosure_le_normal ?_ : _ ≤ M) (P.ker_toBase_le hsurj hv hd hx)
    rintro _ ⟨y, -, rfl⟩
    exact ⟨{y}, Subgroup.subset_normalClosure ⟨y, by simp, rfl⟩⟩
  choose T hT using hfin
  let T' : Finset (Σ v, (P.proj v).ker) := hUfin.toFinset.attach.biUnion fun x =>
    T x.1 (hUker ▸ Subgroup.subset_normalClosure (hUfin.mem_toFinset.1 x.2))
  have hker : π.ker ≤ img (T' : Set _) := by
    rw [← hUker]
    refine Subgroup.normalClosure_le_normal fun x hx => himg _ _ (Finset.coe_subset.2 ?_) (hT x
      (hUker ▸ Subgroup.subset_normalClosure hx))
    exact Finset.subset_biUnion_of_mem (fun x : hUfin.toFinset =>
      T x.1 (hUker ▸ Subgroup.subset_normalClosure (hUfin.mem_toFinset.1 x.2)))
      (Finset.mem_attach _ ⟨x, hUfin.mem_toFinset.2 hx⟩)
  -- the quotients by them
  let R : ∀ w, Set (L w) := fun w =>
    (fun y : (P.proj w).ker => (y : L w)) '' {y | (⟨w, y⟩ : Σ v, (P.proj v).ker) ∈ T'}
  have hR : ∀ w, Subgroup.normalClosure (R w) ≤ (P.proj w).ker := fun w =>
    Subgroup.normalClosure_le_normal (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  let P' : VertexLift Γ (fun w => L w ⧸ Subgroup.normalClosure (R w)) :=
    { proj := fun w => QuotientGroup.lift _ (P.proj w) (hR w)
      section' := fun d => (QuotientGroup.mk' _).comp (P.section' d)
      proj_section' := fun d a => P.proj_section' d a }
  obtain ⟨θ, hθv, -⟩ := P.exists_map P' (fun w => QuotientGroup.mk' _) fun _ _ => rfl
  refine ⟨R v, (T'.finite_toSet.preimage (f := Sigma.mk v) sigma_mk_injective.injOn).image _,
    le_antisymm (hR v) fun y hy => ?_⟩
  have hle : img (T' : Set _) ≤ θ.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨⟨w, z⟩, hz, rfl⟩
    have hz' : QuotientGroup.mk' (Subgroup.normalClosure (R w)) (z : L w) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨z, hz, rfl⟩)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hθv, hz', map_one]
  have h1 : P.vertexHom v y ∈ π.ker := by
    rw [MonoidHom.mem_ker, hv, MonoidHom.mem_ker.1 hy, map_one]
  have h2 := MonoidHom.mem_ker.1 (hle (hker h1))
  rw [hθv, ← map_one (P'.vertexHom v)] at h2
  exact (QuotientGroup.eq_one_iff _).1 (P'.vertexHom_injective v h2)

end VertexLift

/-- **The vertex groups are finitely presented** when the graph is finite, its group is finitely
presented and so are the subgroups at its darts. -/
theorem isFinitelyPresented_grp [Finite V] [Finite D] (Γ : GraphGroup K V D)
    [hΓ : _root_.Group.IsFinitelyPresented Γ.Group]
    (hedge : ∀ d, _root_.Group.IsFinitelyPresented (Γ.edge d)) (v : V) :
    _root_.Group.IsFinitelyPresented (Γ.grp v) := by
  classical
  have hfgΓ : _root_.Group.FG Γ.Group := fg_of_isFinitelyPresented hΓ
  -- free groups onto the vertex groups
  have hfree : ∀ w, ∃ (n : ℕ) (p : FreeGroup (Fin n) →* Γ.grp w), Function.Surjective p := by
    intro w
    have hw : (Γ.grp w).FG := Γ.fg_grp (fun d => by
      exact (_root_.Group.fg_iff_subgroup_fg _).1 (fg_of_isFinitelyPresented (hedge d))) w
    obtain ⟨S, hS, hSfin⟩ := _root_.Group.fg_iff.1 ((_root_.Group.fg_iff_subgroup_fg _).2 hw)
    have : Finite S := hSfin
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
    refine ⟨n, FreeGroup.lift fun i => (e.symm i).1, MonoidHom.range_eq_top.1 ?_⟩
    rw [FreeGroup.range_lift_eq_closure, ← hS]
    exact congrArg _ ((e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe)
  choose n p hp using hfree
  choose m φ hφ E hE hEφ using fun d => (hedge d).out
  have hlift : ∀ d (i : Fin (m d)), ∃ x, (p (Γ.src d) x : K) = φ d (FreeGroup.of i) := fun d i => by
    obtain ⟨x, hx⟩ := hp (Γ.src d) ⟨_, Γ.edge_le d (φ d (FreeGroup.of i)).2⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  choose x hx using hlift
  have hpl : ∀ d y, (p (Γ.src d) (FreeGroup.lift (x d) y) : K) = φ d y := fun d =>
    DFunLike.congr_fun (FreeGroup.ext_hom
      (((Γ.grp _).subtype.comp (p (Γ.src d))).comp (FreeGroup.lift (x d)))
      ((Γ.edge d).subtype.comp (φ d)) fun i => by simp [hx])
  -- finitely many relations make the lifts of the darts homomorphisms
  let R : ∀ w, Set (FreeGroup (Fin (n w))) := fun w =>
    ⋃ (d : D) (h : Γ.src d = w), (h ▸ FreeGroup.lift (x d) : _ →* FreeGroup (Fin (n w))) '' E d
  have hRfin : ∀ w, (R w).Finite := fun w =>
    Set.finite_iUnion fun d => Set.finite_iUnion fun _ => (hE d).image _
  have hRker : ∀ w, Subgroup.normalClosure (R w) ≤ (p w).ker := fun w =>
    Subgroup.normalClosure_le_normal fun y hy => by
      simp only [R, Set.mem_iUnion] at hy
      obtain ⟨d, rfl, r, hr, rfl⟩ := hy
      refine Subtype.ext ((hpl d r).trans ?_)
      rw [show φ d r = 1 from MonoidHom.mem_ker.1 (hEφ d ▸ Subgroup.subset_normalClosure hr)]
      rfl
  have hsec : ∀ d, ((φ d).ker : Subgroup _) ≤
      ((QuotientGroup.mk' (Subgroup.normalClosure (R (Γ.src d)))).comp
        (FreeGroup.lift (x d))).ker := fun d => by
    rw [← hEφ d]
    refine Subgroup.normalClosure_le_normal fun r hr => ?_
    refine (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ?_)
    exact Set.mem_iUnion₂.2 ⟨d, rfl, r, hr, rfl⟩
  let P : VertexLift Γ
      (fun w => ULift.{u} (FreeGroup (Fin (n w)) ⧸ Subgroup.normalClosure (R w))) :=
    { proj := fun w => (QuotientGroup.lift _ (p w) (hRker w)).comp MulEquiv.ulift.toMonoidHom
      section' := fun d => MulEquiv.ulift.symm.toMonoidHom.comp
        (MonoidHom.liftOfSurjective (φ d) (hφ d) ⟨_, hsec d⟩)
      proj_section' := fun d a => by
        obtain ⟨y, rfl⟩ := hφ d a
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
          MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
        exact hpl d y }
  have hfpL : ∀ w, _root_.Group.IsFinitelyPresented
      (ULift.{u} (FreeGroup (Fin (n w)) ⧸ Subgroup.normalClosure (R w))) := fun w =>
    have := _root_.Group.IsFinitelyPresented.quotient (Subgroup.normalClosure (R w))
      ⟨R w, hRfin w, rfl⟩
    _root_.Group.IsFinitelyPresented.equiv MulEquiv.ulift.symm
  have hsurj : ∀ w, Function.Surjective (P.proj w) := fun w a => by
    obtain ⟨y, rfl⟩ := hp w a
    exact ⟨⟨QuotientGroup.mk y⟩, rfl⟩
  have := hfpL v
  exact _root_.Group.IsFinitelyPresented.of_surjective (P.proj v) (hsurj v)
    (P.isFinitelyNormallyGenerated_ker_proj (fun w => fg_of_isFinitelyPresented (hfpL w)) hsurj v)

/-- **The vertex groups have listed presentations** when the group of the finite graph and the
subgroups at its darts have. -/
theorem exists_listed_grp [Finite V] [Finite D] (Γ : GraphGroup K V D)
    (hΓ : ∃ P : Presentation, Nonempty (listedGroup P ≃* Γ.Group))
    (hedge : ∀ d, ∃ P : Presentation, Nonempty (listedGroup P ≃* Γ.edge d)) (v : V) :
    ∃ P : Presentation, Nonempty (listedGroup P ≃* Γ.grp v) :=
  have := isFinitelyPresented_iff_exists_listed.2 hΓ
  isFinitelyPresented_iff_exists_listed.1
    (Γ.isFinitelyPresented_grp (fun d => isFinitelyPresented_iff_exists_listed.2 (hedge d)) v)

end LowDimensionalTopology.GraphGroup
