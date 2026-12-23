/-
Dissections with value zero.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.MatchingDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.Generators
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.Injective
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.RenamedSeams
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.Rigidity
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StripChains

/-!
# Dissections with value zero

If the value of a dissection under a system of discs is zero, a mapping class permutes the seams and
does not act on the cell by the sign of the orientations. It acts on the discs by renaming their
incoming boundaries, so the chain of the dissection is its own negative.

## Main results

* `StatementNotions.OpenModuli.Dissection.chain_eq_zero`: a dissection with value zero is zero.
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily TheoryCalabiYau

attribute [local instance] inhabitedExtendedSimplex

variable {L K : Type u} [Field K] [CharZero K] {d : ℤ}
  {D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d} {X Y Z : Open K d L}

/-- Signs are their own inverses. -/
theorem unit_mul_self (ε : ℤˣ) : ((ε : ℤ) : K) * ((ε : ℤ) : K) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

namespace DiscCells

/-- The value of discs whose outgoing boundaries are renamed. -/
theorem functor_map_comp_relabelHom (W : DiscCells D X Y)
    {f : BoundaryIso Y.obj.boundary Z.obj.boundary} {T} (hT : IsStrip f T)
    {B S : SurfaceFamily (boundaryType X).1 (boundaryType Z).1 0} {i j}
    (h : IsComposite W.surface T B i j) {a b}
    (ha : (orientationTheory L).Glues i j W.orientation ((orientationTheory L).one hT) a) {φ}
    (hφ : IsSmoothIso B S φ) (hb : (orientationTheory L).Carries φ a b)
    (θ : W.surface.Fillings →o S.Fillings)
    (hθ : ∀ A, (θ A).1 = hφ.isEmbeddingFamily.arcs '' (h.left.isEmbeddingFamily.arcs '' A.1)) :
    D.functor.map ((ObjectProperty.homMk (chainClass K d W.list) : X ⟶ Y) ≫ relabelHom f) =
      (S.allFillings b).chains (α := boundaryType X) (β := boundaryType Z) K d
        ((homOfSSet (nerveMap (OrderHom.uliftMap θ).monotone.functor)).mapChains K 0 W.cell) := by
  rw [D.functor.map_comp, W.functor_map]
  exact (congrArg ((show D.functor.obj X ⟶ D.functor.obj Y from (W.surface.allFillings
    W.orientation).chains (α := boundaryType X) (β := boundaryType Y) K d W.cell) ≫ ·)
      (D.value_relabelHom f)).trans
    (IsComposite.chains_comp_strip (α := boundaryType X) (γ := boundaryType Y)
      (γ' := boundaryType Z) hT h ha hφ hb θ hθ W.cell)

/-- The value of discs whose incoming boundaries are renamed. -/
theorem functor_map_relabelHom_comp (W : DiscCells D Y Z)
    {f : BoundaryIso X.obj.boundary Y.obj.boundary} {T} (hT : IsStrip f T)
    {B S : SurfaceFamily (boundaryType X).1 (boundaryType Z).1 0} {i j}
    (h : IsComposite T W.surface B i j) {a b}
    (ha : (orientationTheory L).Glues i j ((orientationTheory L).one hT) W.orientation a) {φ}
    (hφ : IsSmoothIso B S φ) (hb : (orientationTheory L).Carries φ a b)
    (θ : W.surface.Fillings →o S.Fillings)
    (hθ : ∀ A, (θ A).1 = hφ.isEmbeddingFamily.arcs '' (h.right.isEmbeddingFamily.arcs '' A.1)) :
    D.functor.map (relabelHom f ≫ (ObjectProperty.homMk (chainClass K d W.list) : Y ⟶ Z)) =
      (S.allFillings b).chains (α := boundaryType X) (β := boundaryType Z) K d
        ((homOfSSet (nerveMap (OrderHom.uliftMap θ).monotone.functor)).mapChains K 0 W.cell) := by
  rw [D.functor.map_comp, W.functor_map]
  exact (congrArg (· ≫ (show D.functor.obj Y ⟶ D.functor.obj Z from (W.surface.allFillings
    W.orientation).chains (α := boundaryType Y) (β := boundaryType Z) K d W.cell))
      (D.value_relabelHom f)).trans
    (IsComposite.strip_comp_chains (γ := boundaryType X) (γ' := boundaryType Y)
      (β := boundaryType Z) hT h ha hφ hb θ hθ W.cell)

/-- If strips do not change when their outgoing boundaries are renamed, the signs of the list and of
the orientation agree. -/
theorem unit_mul_negOnePow [CharZero K] (W : DiscCells D X Y) [Subsingleton W.surface.Fillings]
    (hW : W.free = 0) {f : BoundaryIso Y.obj.boundary Y.obj.boundary} {T} (hT : IsStrip f T)
    {B : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0} {i j}
    (h : IsComposite W.surface T B i j) {a} {k : ℤ}
    (ha : (orientationTheory L).Glues i j W.orientation ((orientationTheory L).one hT) a) {φ}
    (hφ : IsSmoothIso B W.surface φ) (hk : (orientationTheory L).Carries φ a
      (if Even k then W.orientation else (orientationTheory L).neg W.orientation)) {u : ℤˣ}
    (hu : (ObjectProperty.homMk (chainClass K d W.list) : X ⟶ Y) = ((u : ℤ) : K) •
      (ObjectProperty.homMk (chainClass K d W.list) : X ⟶ Y) ≫ relabelHom f) :
    ((u : ℤ) : K) * (((d * k).negOnePow : ℤ) : K) = 1 := by
  have h1 := W.functor_map_comp_relabelHom hT h ha hφ hk .id fun A =>
    congrArg Subtype.val (Subsingleton.elim A ⟨_, hφ.isFilling (A.2.image h.left.isEmbeddingFamily
      (hT.surjective_left h) (.refl _) f.intervals.symm h.incoming fun k b z => by
        obtain ⟨k, rfl⟩ := f.intervals.surjective k
        rw [Equiv.symm_apply_apply]
        exact hT.outgoing_eq h k b z)⟩)
  rw [show (homOfSSet (nerveMap (OrderHom.uliftMap
    (OrderHom.id (α := W.surface.Fillings))).monotone.functor)).mapChains K 0 = .id from
      chains_ext fun σ => Hom.mapChains_chain _ _, LinearMap.id_apply, chains_allFillings_ite] at h1
  have h2 := W.functor_map
  rw [hu, D.functor.map_smul, h1] at h2
  exact smul_left_injective K ((map_ne_zero_iff _ (W.isDiscs_surface.injective_chains
    (α := boundaryType X) (β := boundaryType Y) W.isThick_surface K
    (.inr (hW ▸ Multiset.nodup_zero)) W.orientation)).2 W.cell_ne_zero)
      (((smul_smul _ _ _).symm.trans h2).trans (one_smul K _).symm)

/-- If discs do not change when their incoming boundaries are renamed, the cell is carried to
itself up to the signs of the list and of the orientation. -/
theorem cell_eq_smul [CharZero K] (W : DiscCells D X Y) (hW : Even d ∨ W.free.Nodup)
    {f : BoundaryIso X.obj.boundary X.obj.boundary} {T} (hT : IsStrip f T)
    {B : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0} {i j}
    (h : IsComposite T W.surface B i j) {a} {k : ℤ}
    (ha : (orientationTheory L).Glues i j ((orientationTheory L).one hT) W.orientation a) {φ}
    (hφ : IsSmoothIso B W.surface φ) (hk : (orientationTheory L).Carries φ a
      (if Even k then W.orientation else (orientationTheory L).neg W.orientation)) {u : ℤˣ}
    (hu : (ObjectProperty.homMk (chainClass K d W.list) : X ⟶ Y) = ((u : ℤ) : K) •
      relabelHom f ≫ (ObjectProperty.homMk (chainClass K d W.list) : X ⟶ Y))
    (θ : W.surface.Fillings →o W.surface.Fillings)
    (hθ : ∀ A, (θ A).1 = hφ.isEmbeddingFamily.arcs '' (h.right.isEmbeddingFamily.arcs '' A.1)) :
    W.cell = (((u : ℤ) : K) * (((d * k).negOnePow : ℤ) : K)) •
      (homOfSSet (nerveMap (OrderHom.uliftMap θ).monotone.functor)).mapChains K 0 W.cell := by
  have h1 := W.functor_map_relabelHom_comp hT h ha hφ hk θ hθ
  rw [chains_allFillings_ite] at h1
  have h2 := W.functor_map
  rw [hu, D.functor.map_smul, h1] at h2
  exact W.isDiscs_surface.injective_chains (α := boundaryType X) (β := boundaryType Y)
    W.isThick_surface K hW W.orientation
      (h2.symm.trans ((smul_smul _ _ _).trans (map_smul _ _ _).symm))

end DiscCells

namespace Dissection

variable [CharZero K] {S : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0}
  (p : Dissection D S) (hY : Y.obj.boundary.numOpen = 0)

include hY

/-- **Mapping classes that fix the seams** of a dissection act on its cell by the signs of the
orientations, unless the chain of the dissection is zero. -/
theorem chainRep_cell (hp : p.chain ≠ 0) (hd : Even d ∨ p.discs.free.Nodup)
    {g : p.glued.MappingClassGroup}
    (hg : g • p.addStrips p.discs.least = p.addStrips p.discs.least) :
    chainRep p.glued.fillingsAction K g p.cell =
      (((d * (orientationTheory L).parity g).negOnePow : ℤ) : K) • p.cell := by
  have hT := isSmooth_orientationTheory L
  have hZ := p.isComposite.isThick p.strips.isThick_surface p.discs.isThick_surface
  have hl := p.isComposite.left.isEmbeddingFamily
  have hr := p.isComposite.right.isEmbeddingFamily
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  have hγ : IsSmoothIso p.glued p.glued fun _ => γ.1 := γ.2
  obtain ⟨f, h1, h2, h3⟩ := p.exists_boundaryIso p hY hγ hg
  -- the strips and the discs do not change when the seams are renamed
  obtain ⟨T, hT'⟩ := SurfaceFamily.exists_isStrip 0 f p.middle.property
  obtain ⟨B, i₁, j₁, hB⟩ := exists_isComposite p.strips.surface T
  obtain ⟨C, i₂, j₂, hC⟩ := exists_isComposite T p.discs.surface
  obtain ⟨φ, hφ⟩ := p.strips.exists_isSmoothIso
    (hT'.isThick_right hB p.strips.isThick_surface) (by
      have := hT'.isDiscs_right hB p.strips.isDiscs_surface
      rwa [← h1] at this)
  obtain ⟨ψ, hψ, hψ'⟩ := p.areStripsDiscs.exists_isSmoothIso p.isComposite hY
    p.discs.isThick_surface p.discs.isDiscs_surface h2 hT' hC hγ default h3
  -- the mapping class is the one of the two isomorphisms
  obtain ⟨g, hi, hj, hpar⟩ := p.isComposite.exists_diffeomorphism hT' hB hC hφ hψ
  have hgs (s) : g • hr.arcs (.mk (p.discs.surface.collarStrip default (.inl s)).arc) =
      hr.arcs (.mk (p.discs.surface.collarStrip default (.inl (f.intervals s))).arc) := by
    have key (b z) : g.1 (p.right b (p.discs.surface.incoming s default z)) =
        p.right b (p.discs.surface.incoming (f.intervals s) default z) := by
      obtain rfl := Subsingleton.elim b default
      have h4 := hT'.collarStrip_left hC default (.inl (f.intervals s)) z
      rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply] at h4
      exact (congrArg (fun x => g.1 (p.right default x))
        ((congrArg _ h4.symm).trans (hψ.incoming s default z)).symm).trans (hj default _)
    exact congrArg ZerothHomotopy.mk (Subtype.ext (ContinuousMap.ext fun t => key _ _))
  have hgγ : (g : p.glued.MappingClassGroup) = γ := by
    refine QuotientGroup.eq.2 (p.areStripsDiscs.mem_isotopies p.isComposite hZ hY default
      (fun s => ?_) fun x hx => ?_)
    · rw [mul_smul, inv_smul_eq_iff, hgs]
      exact h3 s
    · obtain ⟨x', h4, h5⟩ := hψ' x hx
      rw [show (g⁻¹ * γ).1 (p.right default x) = p.right default (ψ default (j₂ default x')) from
        g.1.symm_apply_eq.2 (h4.trans (hj default x').symm)]
      exact (hr.isOpenEmbedding default).continuous.image_connectedComponent_subset x ⟨_, h5, rfl⟩
  -- the signs
  obtain ⟨o, ho⟩ :=
    (orientationTheory L).exists_glues p.isComposite p.strips.orientation p.discs.orientation
  obtain ⟨a, ha⟩ := (orientationTheory L).exists_glues hB p.strips.orientation
    ((orientationTheory L).one hT')
  obtain ⟨c, hc⟩ := (orientationTheory L).exists_glues hC ((orientationTheory L).one hT')
    p.discs.orientation
  obtain ⟨b, hk⟩ := hT.exists_carries hφ a
  obtain ⟨k, rfl⟩ := exists_eq_ite hT b p.strips.orientation
  obtain ⟨b, hm⟩ := hT.exists_carries hψ c
  obtain ⟨m, rfl⟩ := exists_eq_ite hT b p.discs.orientation
  have hpar := hpar ho ha hc hk hm
  obtain ⟨u, hu⟩ := CellList.IsDiscs.exists_homMk_eq_comp_relabelHom (K := K) (d := d) (X := X) f
    p.strips.isDiscs_list (l' := p.strips.list) (by
      have h7 := p.strips.isDiscs_list
      rw [h1] at h7
      exact h7)
  obtain ⟨v, hv⟩ := CellList.IsDiscs.exists_homMk_eq_relabelHom_comp (K := K) (d := d) (Z := Y) f
    p.discs.isDiscs_list (l' := p.discs.list) (by
      have h7 := p.discs.isDiscs_list
      rw [h2] at h7
      exact h7)
  have huv : ((u : ℤ) : K) = ((v : ℤ) : K) := by
    have h8 : p.chain = (((u : ℤ) : K) * ((v : ℤ) : K)) • p.chain := by
      have h9 := congrArg (((v : ℤ) : K) • ·) hv
      simp only [smul_smul, unit_mul_self, one_smul] at h9
      conv_lhs =>
        rw [chain, hu, Linear.smul_comp, Category.assoc, ← h9, Linear.comp_smul, smul_smul]
      rfl
    have h9 := smul_left_injective K hp (h8.symm.trans (one_smul K _).symm)
    rw [← mul_one ((u : ℤ) : K), ← unit_mul_self v, ← mul_assoc, h9, one_mul]
  have := p.subsingleton_fillings
  have hu' := p.strips.unit_mul_negOnePow p.free_strips hT' hB ha hφ hk hu
  -- the filling systems
  let θ : p.discs.surface.Fillings →o p.discs.surface.Fillings :=
    ⟨fun A => ⟨hψ.isEmbeddingFamily.arcs '' (hC.right.isEmbeddingFamily.arcs '' A.1),
      hψ.isFilling (A.2.image hC.right.isEmbeddingFamily (hT'.surjective_right hC) f.intervals
        (.refl _) (hT'.incoming_eq hC) hC.outgoing)⟩, fun _ _ h => image_mono (image_mono h)⟩
  have hv' := p.discs.cell_eq_smul hd hT' hC hc hψ hm hv θ fun _ => rfl
  have hθ (A) : (g : p.glued.MappingClassGroup) • p.addStrips (θ A) = p.addStrips A := by
    have hρ := hψ.isEmbeddingFamily.comp hC.right.isEmbeddingFamily
    have h8 : hr.arcs '' (θ A).1 = (hr.comp hρ).arcs '' A.1 := (congrArg (hr.arcs '' ·)
      (hC.right.isEmbeddingFamily.image_arcs_comp hψ.isEmbeddingFamily hρ (fun _ _ => rfl)
        A.1)).trans (hρ.image_arcs_comp hr _ (fun _ _ => rfl) A.1)
    have h9 := IsEmbeddingFamily.image_range_union hl (hr.comp hρ) hl hr
      (hφ.isEmbeddingFamily.comp hB.left.isEmbeddingFamily)
      (fun b => (hφ.surjective b).comp (hT'.surjective_left hB b)) (.refl _)
      (IsSmoothIso.isEmbeddingFamily g.2) hi hj A.1
    rw [IsEmbeddingFamily.image_arcs_eq_self (.refl _) fun _ _ => rfl, ← h8] at h9
    exact Subtype.ext h9
  have hθ' (x) : chainRep p.glued.fillingsAction K g ((homOfSSet
      (nerveMap (OrderHom.uliftMap p.addStrips).monotone.functor)).mapChains K 0
        ((homOfSSet (nerveMap (OrderHom.uliftMap θ).monotone.functor)).mapChains K 0 x)) =
      (homOfSSet (nerveMap (OrderHom.uliftMap p.addStrips).monotone.functor)).mapChains K 0 x := by
    refine LinearMap.congr_fun (f := chainRep p.glued.fillingsAction K g ∘ₗ (homOfSSet
      (nerveMap (OrderHom.uliftMap p.addStrips).monotone.functor)).mapChains K 0 ∘ₗ
        (homOfSSet (nerveMap (OrderHom.uliftMap θ).monotone.functor)).mapChains K 0)
          (chains_ext fun σ => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Hom.mapChains_chain, Hom.mapChains_chain,
      Hom.mapChains_chain]
    exact (chainRep_chain _ _ _ _).trans
      (congrArg _ (nerve.ext_of_isThin (funext fun k => congrArg ULift.up (hθ _))))
  have h8 : (d * (orientationTheory L).parity (g : p.glued.MappingClassGroup)).negOnePow =
      (d * k).negOnePow * (d * m).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    obtain ⟨n, hn⟩ := hpar
    exact ⟨d * (n - k - m), by linear_combination d * hn⟩
  rw [← hgγ, cell]
  conv_lhs => rw [hv', map_smul, map_smul, hθ']
  rw [h8, Units.val_mul, Int.cast_mul, ← huv, ← mul_one ((u : ℤ) : K),
    ← unit_mul_self (d * k).negOnePow, ← mul_assoc ((u : ℤ) : K), hu', one_mul]

/-- **A dissection with value zero** is zero. -/
theorem chain_eq_zero (h0 : D.functor.map p.chain = 0) : p.chain = 0 := by
  by_cases hd : Even d ∨ p.discs.free.Nodup
  · by_contra hp
    obtain ⟨o, ho⟩ :=
      (orientationTheory L).exists_glues p.isComposite p.strips.orientation p.discs.orientation
    obtain ⟨k, hk, h⟩ := p.exists_functor_map ho
    obtain ⟨dim, hdim⟩ := p.glued.exists_dim K
    obtain ⟨g, hg, hg'⟩ := (p.isComposite.isThick p.strips.isThick_surface
      p.discs.isThick_surface).exists_chainRep_ne (α := boundaryType X) (β := boundaryType Y) o
        (p.isCell_cell hdim) ((smul_eq_zero.1 (h.symm.trans h0)).resolve_left hk)
    exact hg' (p.chainRep_cell hY hp hd hg)
  · rw [not_or, Int.not_even_iff_odd] at hd
    rw [chain, p.discs.isDiscs_list.chainClass_eq_zero p.middle.property Y.property hd.1 hd.2
      (K := K) (IsUnit.mk0 2 two_ne_zero)]
    exact Limits.comp_zero

end Dissection

end StatementNotions.OpenModuli

end
