import Canon.MatrixFactorization.Equivariant.Morphism

/-!
# Pullback of equivariant matrix factorizations

An equivariant factorization pulls back along a map of spaces to one of the pulled back
potential; the new copies of the Borel subgroup act on the representation trivially.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}

namespace BorelSpace.Morphism

variable (φ : Morphism S' S) {F : S.Point → ℂ}

theorem comap_potentialMul {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : Finset (Root n ℓ) → S.Point → W) :
    φ.comap (S.potentialMul F m) = S'.potentialMul (fun z => F (φ.toFun z)) (φ.comap m) := by
  funext T z
  simp only [potentialMul]
  by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
  · obtain ⟨U, rfl⟩ := h
    rw [comap, comap, Forms.comap_apply_map, Forms.comap_apply_map]
    rfl
  · push Not at h
    rw [comap, comap, Forms.comap_apply_of_forall_ne _ _ h,
      Forms.comap_apply_of_forall_ne _ _ h]
    simp

theorem comap_totalOp {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) (σ : W →ₗ[ℂ] W)
    (d : S.Field W W) {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S'.totalOp (φ.pullRep ρ) σ (φ.comap d) (φ.comap m) = φ.comap (S.totalOp ρ σ d m) := by
  rw [totalOp, totalOp, φ.ce_comap hρ hm, φ.act_comap]
  exact (Forms.comap_add φ.toFun _ _).symm

/-- The pullback of an equivariant factorization along a map of spaces.

See more: oblomkov-rozansky-knot-homology-sheaves p.47
Convention: the copies of the Borel subgroup outside the chosen ones act trivially, and forms are renamed by the increasing choice of copies. -/
def pullbackObj (X : MixedFactorization S F) :
    MixedFactorization S' fun z => F (φ.toFun z) where
  carrier := X.carrier
  rep := φ.pullRep X.rep
  rational := φ.isRationalRep_pullRep X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep h w := X.sign_rep _ w
  diff := φ.comap X.diff
  homogeneous := φ.isHomogeneous_comap X.homogeneous
  filtered := by
    obtain ⟨N, Φ, h0, hN, hanti, hrep, hsign, hraise⟩ := X.filtered
    refine ⟨N, Φ, h0, hN, hanti, fun k h w hw => hrep k _ w hw, hsign, fun T hT z k w hw => ?_⟩
    by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
    · obtain ⟨U, rfl⟩ := h
      rw [comap, Forms.comap_apply_map]
      exact hraise U (fun e => hT (by rw [e, Finset.map_empty])) _ k w hw
    · push Not at h
      rw [comap, Forms.comap_apply_of_forall_ne _ _ h]
      exact Submodule.zero_mem _
  total_total := EquivariantFactorization.total_total_of_const (φ.isRationalRep_pullRep X.rational)
    X.sign_sign (φ.isHomogeneous_comap X.homogeneous).regular
    (φ.isHomogeneous_comap X.homogeneous).parity fun v => by
      have hv := const_mem_cochains (S := S) v
      rw [← φ.comap_single_empty v, φ.comap_totalOp X.rational _ _ hv,
        φ.comap_totalOp X.rational _ _ (X.total_mem_cochains hv), X.total_total _ hv,
        φ.comap_potentialMul]

/-- The pullback of a map. -/
def pullbackMap {X Y : MixedFactorization S F} (f : X ⟶ Y) :
    φ.pullbackObj X ⟶ φ.pullbackObj Y where
  field := φ.comap f.field
  homogeneous := φ.isHomogeneous_comap f.homogeneous
  comm := EquivariantFactorization.comm_of_const (φ.isRationalRep_pullRep X.rational)
    (φ.isRationalRep_pullRep Y.rational) X.sign_sign Y.sign_sign
    (φ.isHomogeneous_comap f.homogeneous).regular (φ.isHomogeneous_comap f.homogeneous).parity
    (φ.isHomogeneous_comap X.homogeneous).parity (φ.isHomogeneous_comap Y.homogeneous).parity
    fun (v : X.carrier) => by
      have hv := const_mem_cochains (S := S) (W := X.carrier) v
      show S'.act X.sign Y.sign (φ.comap f.field) (S'.totalOp (φ.pullRep X.rep) X.sign
          (φ.comap X.diff) (Forms.single ∅ fun _ => v)) =
        S'.totalOp (φ.pullRep Y.rep) Y.sign (φ.comap Y.diff)
          (S'.act X.sign Y.sign (φ.comap f.field) (Forms.single ∅ fun _ => v))
      rw [← φ.comap_single_empty v, φ.comap_totalOp X.rational _ _ hv, φ.act_comap, φ.act_comap,
        f.comm _ hv, φ.comap_totalOp Y.rational _ _ (act_mem_cochains f.homogeneous.regular hv)]

/-- Pullback along a map of spaces, as a functor. -/
def pullback : MixedFactorization S F ⥤
    MixedFactorization S' fun z => F (φ.toFun z) where
  obj := φ.pullbackObj
  map f := φ.pullbackMap f
  map_id X := EquivariantFactorization.Hom.ext <| by
    show φ.comap (S.idField X.carrier) = S'.idField X.carrier
    rw [idField, comap, Forms.comap_single, Finset.map_empty]
    rfl
  map_comp {X Y Z} f g := EquivariantFactorization.Hom.ext
    (Forms.comap_mul φ.toFun (Root.mapCopy_strictMono φ.copies) _ _ g.field f.field)

/-- A homotopy pulls back to a homotopy. -/
theorem act_sub_pullback {X Y : MixedFactorization S F} {f g : X ⟶ Y}
    {k : S.Field X.carrier Y.carrier} (hk : S.IsHomogeneous X.rep X.sign Y.rep Y.sign (-1) k)
    (e : ∀ m ∈ S.cochains X.carrier, S.act X.sign Y.sign (f.field - g.field) m =
      Y.total (S.act X.sign Y.sign k m) + S.act X.sign Y.sign k (X.total m))
    {m : Finset (Root n ℓ') → S'.Point → X.carrier} (hm : m ∈ S'.cochains X.carrier) :
    S'.act X.sign Y.sign (φ.comap f.field - φ.comap g.field) m =
      S'.totalOp (φ.pullRep Y.rep) Y.sign (φ.comap Y.diff) (S'.act X.sign Y.sign (φ.comap k) m) +
        S'.act X.sign Y.sign (φ.comap k)
          (S'.totalOp (φ.pullRep X.rep) X.sign (φ.comap X.diff) m) := by
  have hsub : φ.comap f.field - φ.comap g.field = φ.comap (f.field - g.field) :=
    (φ.comap_sub _ _).symm
  have hfg := (φ.isHomogeneous_comap f.homogeneous).add (φ.isHomogeneous_comap g.homogeneous).neg
  rw [← sub_eq_add_neg, hsub] at hfg
  rw [hsub]
  refine EquivariantFactorization.homotopy_of_const (φ.isRationalRep_pullRep X.rational)
    (φ.isRationalRep_pullRep Y.rational) X.sign_sign Y.sign_sign hfg.parity
    (φ.isHomogeneous_comap hk).regular (φ.isHomogeneous_comap hk).parity
    (φ.isHomogeneous_comap X.homogeneous).parity (φ.isHomogeneous_comap Y.homogeneous).parity
    (fun (v : X.carrier) => ?_) m hm
  have hv := const_mem_cochains (S := S) (W := X.carrier) v
  show S'.act X.sign Y.sign (φ.comap (f.field - g.field)) (Forms.single ∅ fun _ => v) =
    S'.totalOp (φ.pullRep Y.rep) Y.sign (φ.comap Y.diff)
        (S'.act X.sign Y.sign (φ.comap k) (Forms.single ∅ fun _ => v)) +
      S'.act X.sign Y.sign (φ.comap k)
        (S'.totalOp (φ.pullRep X.rep) X.sign (φ.comap X.diff) (Forms.single ∅ fun _ => v))
  rw [← φ.comap_single_empty v, φ.comap_totalOp X.rational _ _ hv, φ.act_comap, φ.act_comap,
    φ.act_comap, φ.comap_totalOp Y.rational _ _ (act_mem_cochains hk.regular hv), e _ hv]
  exact Forms.comap_add φ.toFun _ _

/-- The pullbacks of homotopic maps are homotopic. -/
theorem homotopic_pullback {X Y : MixedFactorization S F} {f g : X ⟶ Y}
    (h : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic (φ.pullbackMap f) (φ.pullbackMap g) := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨φ.comap k, φ.isHomogeneous_comap hk, fun m hm => φ.act_sub_pullback hk e hm⟩

/-- Pullback along a map of spaces, on the homotopy categories.

See more: oblomkov-rozansky-knot-homology-sheaves p.47, the pullbacks along the projections -/
def pullbackHomotopy : LargeHomotopyCategory S F (split := false) ⥤
    LargeHomotopyCategory (split := false) S' fun z => F (φ.toFun z) :=
  CategoryTheory.Quotient.lift _ (φ.pullback ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (φ.homotopic_pullback h)

end BorelSpace.Morphism

end MatrixFactorization
