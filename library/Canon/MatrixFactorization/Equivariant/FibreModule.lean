import Canon.MatrixFactorization.Equivariant.Fibre
import Canon.MatrixFactorization.Equivariant.Group
import Canon.MatrixFactorization.Equivariant.Weight

/-!
# Invariant forms on the fibre of a projection

For a projection that forgets the copy `k` of the Borel subgroup and a representation `W`, the
regular forms on the fibre in the generators of the copy `k`, with values in `W` and invariant
under the torus of the copy `k`, are a rational representation of the smaller group.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The torus of the copy `k`, inside `G × T^(ℓ+1) × T_sc`. -/
def copyTorus (G : Type) [Group G] (k : Fin (ℓ + 1)) (c : Fin n → ℂˣ) :
    StrongGroup G n (ℓ + 1) :=
  (1, Function.update 1 k c, 1)

theorem restrictStrong_copyTorus (k : Fin (ℓ + 1)) (c : Fin n → ℂˣ) :
    restrictStrong G n (Fin.succAboveOrderEmb k) (copyTorus G k c) = 1 := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  simp [restrictStrong, copyTorus]

theorem restrictHom_copyTorus (k : Fin (ℓ + 1)) (c : Fin n → ℂˣ) :
    restrictHom G n (Fin.succAboveOrderEmb k) (strongIncl G n (ℓ + 1) (copyTorus G k c)) = 1 := by
  rw [restrictHom_strongIncl, restrictStrong_copyTorus, map_one]

theorem extendHom_commute (k : Fin (ℓ + 1)) (c : Fin n → ℂˣ) (h : EquivGroup G n ℓ) :
    Commute (extendHom G n k h) (strongIncl G n (ℓ + 1) (copyTorus G k c)) := by
  refine Prod.ext (by simp [copyTorus, strongIncl]) (Prod.ext (funext fun j => ?_)
    (by simp [copyTorus, strongIncl]))
  cases j using Fin.succAboveCases k with
  | x => simp [extendHom, copyTorus, strongIncl]
  | p j => simp [extendHom, copyTorus, strongIncl]

/-- A map to functions on a finite set is regular if each of its values is. -/
theorem regularMaps_pi {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {α : Type*} [Fintype α] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {f : Z → α → V}
    (hf : ∀ a, (fun z => f z a) ∈ regularMaps R V) : f ∈ regularMaps R (α → V) := by
  classical
  have e : f = ∑ a, fun z => LinearMap.single ℂ (fun _ : α => V) a (f z a) := by
    funext z b
    rw [Finset.sum_apply, Finset.sum_apply]
    simp [Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => linearMap_comp_mem_regularMaps _ (hf a)

/-- Regular functions on a product pull back along a regular map of the first factor. -/
theorem prodRing_comp_fst {Z Z' Y : Type*} {R : Subalgebra ℂ (Z → ℂ)}
    {R'' : Subalgebra ℂ (Z' → ℂ)} {R' : Subalgebra ℂ (Y → ℂ)} (φ : Z' → Z)
    (hφ : ∀ a ∈ R, (fun z => a (φ z)) ∈ R'') {f : Z × Y → ℂ} (hf : f ∈ prodRing R R') :
    (fun p : Z' × Y => f (φ p.1, p.2)) ∈ prodRing R'' R' := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact fst_mem_prodRing (hφ a ha)
    · exact snd_mem_prodRing hb
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

namespace BorelSpace.Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)
  {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W)

/-- The action of the torus of the forgotten copy on forms on the fibre. -/
def torusAction (c : Fin n → ℂˣ) (w : Finset (Root n 1) → P.fibre.Point → W) :
    Finset (Root n 1) → P.fibre.Point → W :=
  fun V y => (monomialWeight G (V.map (Root.inner P.copy)) (copyTorus G P.copy c) : ℂ) •
    ρ (strongIncl G n (ℓ + 1) (copyTorus G P.copy c))
      (w V ((strongIncl G n (ℓ + 1) (copyTorus G P.copy c))⁻¹ • y))

/-- The regular forms on the fibre invariant under the torus of the forgotten copy. -/
def fibreModule : Submodule ℂ (Finset (Root n 1) → P.fibre.Point → W) where
  carrier := {w | (∀ V, w V ∈ regularMaps P.fibre.ring W) ∧ ∀ c, P.torusAction ρ c w = w}
  add_mem' {v w} hv hw := ⟨fun V => add_mem (hv.1 V) (hw.1 V), fun c => by
    funext V y
    have h₁ := congrFun (congrFun (hv.2 c) V) y
    have h₂ := congrFun (congrFun (hw.2 c) V) y
    simp only [torusAction, Pi.add_apply, map_add, smul_add] at h₁ h₂ ⊢
    rw [h₁, h₂]⟩
  zero_mem' := ⟨fun V => Submodule.zero_mem _, fun c => by funext V y; simp [torusAction]⟩
  smul_mem' r w hw := ⟨fun V => Submodule.smul_mem _ r (hw.1 V), fun c => by
    funext V y
    have h := congrFun (congrFun (hw.2 c) V) y
    simp only [torusAction, Pi.smul_apply, map_smul, smul_comm _ r] at h ⊢
    rw [h]⟩

theorem mem_fibreModule {w : Finset (Root n 1) → P.fibre.Point → W} :
    w ∈ P.fibreModule ρ ↔
      (∀ V, w V ∈ regularMaps P.fibre.ring W) ∧ ∀ c, P.torusAction ρ c w = w :=
  Iff.rfl

/-- The smaller group on forms on the fibre. -/
def rawRep : Representation ℂ (EquivGroup G n ℓ) (Finset (Root n 1) → P.fibre.Point → W) where
  toFun h :=
    { toFun := fun w V y => ((h.2.2.2 : ℂ)⁻¹ ^ V.card) •
        ρ (extendHom G n P.copy h) (w V ((extendHom G n P.copy h)⁻¹ • y))
      map_add' := fun v w => funext fun V => funext fun y => by simp
      map_smul' := fun r w => funext fun V => funext fun y => by simp [smul_comm r] }
  map_one' := by
    refine LinearMap.ext fun w => funext fun V => funext fun y => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun w => funext fun V => funext fun y => ?_
    show ((g * h).2.2.2 : ℂ)⁻¹ ^ V.card • ρ (extendHom G n P.copy (g * h))
        (w V ((extendHom G n P.copy (g * h))⁻¹ • y)) =
      (g.2.2.2 : ℂ)⁻¹ ^ V.card • ρ (extendHom G n P.copy g) ((h.2.2.2 : ℂ)⁻¹ ^ V.card •
        ρ (extendHom G n P.copy h)
          (w V ((extendHom G n P.copy h)⁻¹ • (extendHom G n P.copy g)⁻¹ • y)))
    rw [map_mul, map_mul, mul_inv_rev, SemigroupAction.mul_smul, Module.End.mul_apply, map_smul,
      ← mul_smul ((g.2.2.2 : ℂ)⁻¹ ^ V.card), ← mul_pow]
    congr 2
    simp [mul_comm]

@[simp] theorem rawRep_apply (h : EquivGroup G n ℓ)
    (w : Finset (Root n 1) → P.fibre.Point → W) (V : Finset (Root n 1)) (y : P.fibre.Point) :
    P.rawRep ρ h w V y = ((h.2.2.2 : ℂ)⁻¹ ^ V.card) •
      ρ (extendHom G n P.copy h) (w V ((extendHom G n P.copy h)⁻¹ • y)) :=
  rfl

theorem rawRep_mem {w : Finset (Root n 1) → P.fibre.Point → W} (hw : w ∈ P.fibreModule ρ)
    (h : EquivGroup G n ℓ) : P.rawRep ρ h w ∈ P.fibreModule ρ := by
  refine ⟨fun V => Submodule.smul_mem _ _ (mapRep_mem_regularMaps (ρ := ρ) _ (hw.1 V)),
    fun c => ?_⟩
  funext V y
  have hc := extendHom_commute (G := G) (n := n) P.copy c h
  have he := congrFun (congrFun (hw.2 c) V) ((extendHom G n P.copy h)⁻¹ • y)
  simp only [torusAction, rawRep_apply, map_smul] at he ⊢
  conv_rhs => rw [← he]
  rw [map_smul, smul_comm, ← Module.End.mul_apply, ← map_mul, hc.symm.eq, map_mul,
    Module.End.mul_apply]
  simp only [← SemigroupAction.mul_smul, ← mul_inv_rev, hc.eq]

/-- The representation of the smaller group on invariant forms on the fibre. -/
def fibreRep : Representation ℂ (EquivGroup G n ℓ) (P.fibreModule ρ) where
  toFun h := (P.rawRep ρ h).restrict fun _ hw => P.rawRep_mem ρ hw h
  map_one' := LinearMap.ext fun w => Subtype.ext (by
    show P.rawRep ρ 1 w.1 = w.1
    rw [map_one]; rfl)
  map_mul' g h := LinearMap.ext fun w => Subtype.ext (by
    show P.rawRep ρ (g * h) w.1 = P.rawRep ρ g (P.rawRep ρ h w.1)
    rw [map_mul]; rfl)

theorem isRationalRep_fibreRep (hρ : IsRationalRep R₀ ρ) :
    IsRationalRep R₀ (P.fibreRep ρ) := by
  intro w
  refine codRestrict_mem_regularMaps (f := fun h => P.rawRep ρ h w.1) ?_
    fun h => P.rawRep_mem ρ w.2 h
  refine regularMaps_pi fun V => ?_
  show (fun (h : EquivGroup G n ℓ) (y : P.fibre.Point) => ((h.2.2.2 : ℂ)⁻¹ ^ V.card) •
    ρ (extendHom G n P.copy h) (w.1 V ((extendHom G n P.copy h)⁻¹ • y))) ∈ _
  have hμ : (fun h : EquivGroup G n ℓ => (h.2.2.2 : ℂ)⁻¹ ^ V.card) ∈ equivGroupRing R₀ n ℓ := by
    have : (fun h : EquivGroup G n ℓ => (h.2.2.2 : ℂ)⁻¹) ∈ equivGroupRing R₀ n ℓ :=
      Algebra.subset_adjoin (Or.inr (by simp))
    exact Subalgebra.pow_mem _ this _
  refine smul_mem_regularMaps hμ ?_
  refine regularMaps_induction (P := fun f =>
    (fun (h : EquivGroup G n ℓ) (y : P.fibre.Point) =>
      ρ (extendHom G n P.copy h) (f ((extendHom G n P.copy h)⁻¹ • y))) ∈
        regularMaps (equivGroupRing R₀ n ℓ) (P.fibre.Point → W)) (w.2.1 V) (fun a ha v => ?_)
    fun f g hf hg => by simpa [Pi.add_def] using add_mem hf hg
  have h₁ : (fun (h : EquivGroup G n ℓ) (y : P.fibre.Point) =>
      a ((extendHom G n P.copy h)⁻¹ • y)) ∈
        regularMaps (equivGroupRing R₀ n ℓ) (P.fibre.Point → ℂ) :=
    curry_mem_regularMaps (prodRing_comp_fst (fun h => (extendHom G n P.copy h)⁻¹)
      (fun f hf => mem_equivGroupRing_comp_extendHom P.copy
        (inv_mem_equivGroupRing P.fibre.regular_inv hf)) (P.fibre.regular_smul a ha))
  have h₂ : (fun h : EquivGroup G n ℓ => ρ (extendHom G n P.copy h) v) ∈
      regularMaps (equivGroupRing R₀ n ℓ) W :=
    comp_mem_regularMaps (fun h => extendHom G n P.copy h)
      (fun f hf => mem_equivGroupRing_comp_extendHom P.copy hf) (hρ v)
  have := bilinear_mem_regularMaps
    (LinearMap.mk₂ ℂ (fun (c : P.fibre.Point → ℂ) (u : W) => fun y => c y • u)
      (fun c d u => funext fun y => add_smul (c y) (d y) u)
      (fun r c u => funext fun y => mul_smul r (c y) u)
      (fun c u u' => funext fun y => smul_add (c y) u u')
      (fun r c u => funext fun y => smul_comm (c y) r u)) h₁ h₂
  simpa using this

/-- The parity of forms on the fibre: that of the values times that of the monomial. -/
def fibreSign (σ : W →ₗ[ℂ] W) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) :
    P.fibreModule ρ →ₗ[ℂ] P.fibreModule ρ :=
  ({ toFun := fun w V y => (-1 : ℂ) ^ V.card • σ (w V y)
     map_add' := fun v w => funext fun V => funext fun y => by simp
     map_smul' := fun r w => funext fun V => funext fun y => by simp [smul_comm r] } :
    (Finset (Root n 1) → P.fibre.Point → W) →ₗ[ℂ] Finset (Root n 1) → P.fibre.Point → W).restrict
    fun w hw => ⟨fun V => Submodule.smul_mem _ ((-1 : ℂ) ^ V.card)
      (linearMap_comp_mem_regularMaps σ (hw.1 V)), fun c => by
        funext V y
        have he := congrFun (congrFun (hw.2 c) V) y
        simp only [torusAction] at he
        simp only [torusAction, LinearMap.coe_mk, AddHom.coe_mk, map_smul]
        conv_rhs => rw [← he]
        rw [map_smul, hσρ, smul_comm]⟩

@[simp] theorem fibreSign_apply (σ : W →ₗ[ℂ] W) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w))
    (w : P.fibreModule ρ) (V : Finset (Root n 1)) (y : P.fibre.Point) :
    (P.fibreSign ρ σ hσρ w).1 V y = (-1 : ℂ) ^ V.card • σ (w.1 V y) :=
  rfl

/-- A form on the target with values in invariant forms on the fibre, as a form on the source. -/
abbrev flattenFibre (m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) :
    Finset (Root n (ℓ + 1)) → S'.Point → W :=
  P.flatten fun U x => (m U x).1

theorem flattenFibre_add (m m' : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) :
    P.flattenFibre ρ (m + m') = P.flattenFibre ρ m + P.flattenFibre ρ m' :=
  P.flatten_add (fun U x => (m U x).1) fun U x => (m' U x).1

theorem flattenFibre_injective : Function.Injective (P.flattenFibre ρ) := fun m m' h => by
  have := congrArg P.unflatten h
  rw [unflatten_flatten, unflatten_flatten] at this
  funext U x
  exact Subtype.ext (congrFun (congrFun this U) x)

/-- The value of a flattened form. -/
theorem flatten_apply_join (m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ)
    (U : Finset (Root n ℓ)) (V : Finset (Root n 1)) (x : S.Point) (y : P.fibre.Point) :
    P.flattenFibre ρ m (Root.join P.copy U V) (P.equiv.symm (x, y)) =
      Root.joinSign P.copy U V • (m U x).1 V y := by
  simp [flatten]

/-- Invariance of a form on the source under the torus of the forgotten copy. -/
def IsFibreInvariant (m : Finset (Root n (ℓ + 1)) → S'.Point → W) : Prop :=
  ∀ c, S'.formRep ρ (copyTorus G P.copy c) m = m

theorem monomialWeight_join (U : Finset (Root n ℓ)) (V : Finset (Root n 1))
    (s : StrongGroup G n (ℓ + 1)) :
    monomialWeight G (Root.join P.copy U V) s =
      monomialWeight G U (restrictStrong G n (Fin.succAboveOrderEmb P.copy) s) *
        monomialWeight G (V.map (Root.inner P.copy)) s := by
  rw [Root.join, monomialWeight_union (Root.disjoint_outer_inner P.copy U V), MonoidHom.mul_apply,
    monomialWeight_map]

theorem monomialWeight_copyTorus (U : Finset (Root n ℓ)) (V : Finset (Root n 1))
    (c : Fin n → ℂˣ) :
    monomialWeight G (Root.join P.copy U V) (copyTorus G P.copy c) =
      monomialWeight G (V.map (Root.inner P.copy)) (copyTorus G P.copy c) := by
  rw [P.monomialWeight_join, restrictStrong_copyTorus, map_one, one_mul]

theorem isFibreInvariant_flatten (m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) :
    P.IsFibreInvariant ρ (P.flattenFibre ρ m) := by
  intro c
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join P.copy U V = T := ⟨_, _, Root.join_parts P.copy T⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
  have he := congrFun (congrFun ((m U x).2.2 c) V) y
  simp only [torusAction] at he
  simp only [formRep, Pi.smul_apply, mapRep_apply, P.monomialWeight_copyTorus]
  rw [P.equiv_symm_smul, map_inv, restrictHom_copyTorus, inv_one, one_smul,
    P.flatten_apply_join, P.flatten_apply_join, map_smul, smul_comm, he]

theorem flatten_mem_cochains {m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ}
    (hm : m ∈ S.cochains (P.fibreModule ρ)) : P.flattenFibre ρ m ∈ S'.cochains W := fun T => by
  have h : ∀ (V : Finset (Root n 1)), ∀ f ∈ regularMaps S.ring (P.fibreModule ρ),
      (fun p : S.Point × P.fibre.Point => (f p.1).1 V p.2) ∈
        regularMaps (prodRing S.ring P.fibre.ring) W := fun V f hf => by
    refine regularMaps_induction (P := fun f => (fun p : S.Point × P.fibre.Point =>
      (f p.1).1 V p.2) ∈ regularMaps (prodRing S.ring P.fibre.ring) W) hf (fun a ha v => ?_)
      fun f g hf hg => add_mem hf hg
    show (fun p : S.Point × P.fibre.Point => a p.1 • v.1 V p.2) ∈ _
    exact smul_mem_regularMaps (fst_mem_prodRing ha) (comp_mem_regularMaps Prod.snd
      (fun b hb => snd_mem_prodRing hb) (v.2.1 V))
  exact Submodule.smul_mem _ _ (comp_mem_regularMaps P.equiv
    (fun a ha => P.mem_ring_of_mem_prodRing ha) (h _ _ (hm (Root.outerPart P.copy T))))

theorem unflatten_mem {m : Finset (Root n (ℓ + 1)) → S'.Point → W} (hm : m ∈ S'.cochains W)
    (hi : P.IsFibreInvariant ρ m) (U : Finset (Root n ℓ)) (x : S.Point) :
    P.unflatten m U x ∈ P.fibreModule ρ := by
  refine ⟨fun V => Submodule.smul_mem _ (Root.joinSign P.copy U V)
    (section_vec_mem_regularMaps (comp_mem_regularMaps P.equiv.symm
      (fun a ha => (P.ring_iff a).1 ha) (hm _)) x), fun c => ?_⟩
  funext V y
  have he := congrFun (congrFun (hi c) (Root.join P.copy U V)) (P.equiv.symm (x, y))
  simp only [formRep, Pi.smul_apply, mapRep_apply, P.monomialWeight_copyTorus] at he
  rw [P.equiv_symm_smul, map_inv, restrictHom_copyTorus, inv_one, one_smul] at he
  simp only [torusAction, unflatten, map_smul]
  rw [smul_comm, he]

theorem unflatten_regular {m : Finset (Root n (ℓ + 1)) → S'.Point → W} (hm : m ∈ S'.cochains W)
    (hi : P.IsFibreInvariant ρ m) (U : Finset (Root n ℓ)) :
    (fun x => (⟨P.unflatten m U x, P.unflatten_mem ρ hm hi U x⟩ : P.fibreModule ρ)) ∈
      regularMaps S.ring (P.fibreModule ρ) := by
  refine codRestrict_mem_regularMaps (f := fun x => P.unflatten m U x)
    (regularMaps_pi fun V => ?_) _
  exact Submodule.smul_mem _ (Root.joinSign P.copy U V) (curry_vec_mem_regularMaps
    (comp_mem_regularMaps P.equiv.symm (fun a ha => (P.ring_iff a).1 ha) (hm _)))

/-- Flattening is linear over scalar forms. -/
theorem flattenFibre_scalarMul (α : Finset (Root n ℓ) → S.Point → ℂ)
    (m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) :
    P.flattenFibre ρ (Forms.scalarMul α m) =
      Forms.scalarMul (P.toMorphism.comap α) (P.flattenFibre ρ m) := by
  refine Eq.trans ?_ (P.flatten_scalarMul α fun U x => (m U x).1)
  refine congrArg P.flatten (funext fun U => funext fun x => ?_)
  simp only [Forms.scalarMul, Forms.mul, Submodule.coe_sum, Submodule.coe_smul,
    LinearMap.lsmul_apply, Forms.id_pow]

end BorelSpace.Projection

end MatrixFactorization
