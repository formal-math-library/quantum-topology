import Canon.MatrixFactorization.Equivariant.Setting

/-!
# Chevalley–Eilenberg cochains of the unipotent radicals

On a space with an action of `G × B^ℓ × T_sc`, the cochains with values in a rational
representation `W` are the forms with values in the regular maps to `W`, and the differential is
the Chevalley–Eilenberg differential of the Lie algebra of `U^ℓ`: on a value it is
`∑ ξ_a X_a`, and on generators `d ξ_{il} = - ∑_{i<j<l} ξ_{ij} ξ_{jl}`.

We prove that it preserves regularity, is linear there, is a derivation for products along
equivariant bilinear maps and has square zero.
-/

noncomputable section

open Matrix

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- A representation is rational when every orbit map is regular. -/
def IsRationalRep (R₀ : Subalgebra ℂ (G → ℂ)) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) : Prop :=
  ∀ v, (fun h => ρ h v) ∈ regularMaps (equivGroupRing R₀ n ℓ) W

theorem isRationalRep_trivial :
    IsRationalRep R₀ (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) := fun v => by
  simpa using const_mem_regularMaps v

theorem rootSubgroup_zero (a : Root n ℓ) : rootSubgroup (G := G) a 0 = 1 := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have : borelTransvection a.row a.col a.row_lt_col 0 = 1 := Subtype.ext (Units.ext (by simp))
  simp [rootSubgroup, this]

theorem rootSubgroup_add (a : Root n ℓ) (s t : ℂ) :
    rootSubgroup (G := G) a (s + t) = rootSubgroup a s * rootSubgroup a t := by
  refine Prod.ext (by simp [rootSubgroup]) (Prod.ext ?_ (by simp [rootSubgroup]))
  have : borelTransvection a.row a.col a.row_lt_col (s + t) =
      borelTransvection a.row a.col a.row_lt_col s *
        borelTransvection a.row a.col a.row_lt_col t :=
    Subtype.ext (Units.ext (transvection_mul_transvection_same _ _ a.row_lt_col.ne _ _).symm)
  funext k
  by_cases hk : k = a.copy
  · subst hk
    simp [rootSubgroup, this]
  · simp [rootSubgroup, hk]

theorem rootSubgroup_inv (a : Root n ℓ) (t : ℂ) :
    (rootSubgroup (G := G) a t)⁻¹ = rootSubgroup a (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← rootSubgroup_add, add_neg_cancel, rootSubgroup_zero])

/-- A regular function on the group is polynomial along a root subgroup. -/
theorem comp_rootSubgroup_mem_polyRing (a : Root n ℓ) (k : ℂ) {f : EquivGroup G n ℓ → ℂ}
    (hf : f ∈ equivGroupRing R₀ n ℓ) : (fun t => f (rootSubgroup a (k * t))) ∈ polyRing := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨b, -, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact polyRing.algebraMap_mem (b 1)
    · by_cases hk : p.1 = a.copy
      · by_cases he : a.row = p.2.1 ∧ a.col = p.2.2
        · have hne : p.2.1 ≠ p.2.2 := he.1 ▸ he.2 ▸ a.row_lt_col.ne
          convert polyRing.smul_mem id_mem_polyRing k using 1
          funext t
          simp [rootSubgroup, hk, transvection, he.1, he.2, hne]
        · convert polyRing.algebraMap_mem ((1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2) using 1
          funext t
          simp [rootSubgroup, hk, transvection, he, Pi.algebraMap_apply]
      · convert polyRing.algebraMap_mem ((1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2) using 1
        funext t
        simp [rootSubgroup, hk, Pi.algebraMap_apply]
    · convert polyRing.one_mem using 1
      funext t
      have hd : ¬(a.row = p.2 ∧ a.col = p.2) := fun e => a.row_lt_col.ne (e.1.trans e.2.symm)
      by_cases hk : p.1 = a.copy <;> simp [rootSubgroup, hk, transvection, hd]
    · have h1 : (fun _ : ℂ => (1 : ℂ)) ∈ polyRing := polyRing.one_mem
      rcases hx with rfl | rfl | rfl | rfl <;> simpa [rootSubgroup] using h1
  | algebraMap c => exact polyRing.algebraMap_mem c
  | add x y _ _ hx hy => exact polyRing.add_mem hx hy
  | mul x y _ _ hx hy => exact polyRing.mul_mem hx hy

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ) {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [AddCommGroup W''] [Module ℂ W'']

/-- The action on maps from the space to a representation: `(h f) z = ρ h (f (h⁻¹ z))`. -/
def mapRep (ρ : Representation ℂ (EquivGroup G n ℓ) W) :
    Representation ℂ (EquivGroup G n ℓ) (S.Point → W) where
  toFun h := LinearMap.pi fun z => (ρ h).comp (LinearMap.proj (h⁻¹ • z))
  map_one' := by
    refine LinearMap.ext fun f => funext fun z => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun f => funext fun z => ?_
    simp [SemigroupAction.mul_smul]

@[simp] theorem mapRep_apply (ρ : Representation ℂ (EquivGroup G n ℓ) W)
    (h : EquivGroup G n ℓ) (f : S.Point → W) (z : S.Point) :
    S.mapRep ρ h f z = ρ h (f (h⁻¹ • z)) :=
  rfl

/-- The action of the Lie algebra element of a root on maps to a representation. -/
def lie (ρ : Representation ℂ (EquivGroup G n ℓ) W) (a : Root n ℓ) (f : S.Point → W) :
    S.Point → W :=
  curveDeriv fun t => S.mapRep ρ (rootSubgroup a t) f

variable {S} {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {ρ'' : Representation ℂ (EquivGroup G n ℓ) W''}

/-- A translate of a regular map is regular. -/
theorem mapRep_mem_regularMaps (h : EquivGroup G n ℓ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) : S.mapRep ρ h f ∈ regularMaps S.ring W :=
  linearMap_comp_mem_regularMaps (ρ h) (f := fun z => f (h⁻¹ • z))
    (comp_mem_regularMaps (fun z => h⁻¹ • z)
      (fun a ha => section_mem_of_mem_prodRing (S.regular_smul a ha) h⁻¹) hf)

/-- The translates of a regular map along a root subgroup form a polynomial curve. -/
theorem curve_mem (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) :
    (fun t => S.mapRep ρ (rootSubgroup a t) f) ∈ regularMaps polyRing (S.Point → W) := by
  refine regularMaps_induction
    (P := fun f => (fun t => S.mapRep ρ (rootSubgroup a t) f) ∈ regularMaps polyRing (S.Point → W))
    hf (fun b hb v => ?_) (fun f g hf hg => ?_)
  rotate_left
  · simp only [map_add]
    exact add_mem hf hg
  have h₁ : (fun t => ρ (rootSubgroup a t) v) ∈ regularMaps polyRing W := by
    simpa using comp_mem_regularMaps (R' := polyRing) (fun t => rootSubgroup a ((1 : ℂ) * t))
      (fun f hf => comp_rootSubgroup_mem_polyRing a 1 hf) (hρ v)
  have h₂ : (fun t z => b ((rootSubgroup (G := G) a t)⁻¹ • z)) ∈ regularMaps polyRing (S.Point → ℂ) := by
    simpa [rootSubgroup_inv] using comp_mem_regularMaps (R' := polyRing)
      (fun t => rootSubgroup a ((-1 : ℂ) * t))
      (fun f hf => comp_rootSubgroup_mem_polyRing a (-1) hf)
      (curry_mem_regularMaps (S.regular_smul b hb))
  have := bilinear_mem_regularMaps
    (LinearMap.mk₂ ℂ (fun (c : S.Point → ℂ) (w : W) => fun z => c z • w)
      (fun c d w => funext fun z => add_smul (c z) (d z) w)
      (fun r c w => funext fun z => mul_smul r (c z) w)
      (fun c v w => funext fun z => smul_add (c z) v w)
      (fun r c w => funext fun z => smul_comm (c z) r w)) h₂ h₁
  convert this using 2 with t
  funext z
  simp

theorem curveDeriv_mem {V : Type*} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V}
    {c : ℂ → V} (hc : c ∈ regularMaps polyRing V) (hU : ∀ t, c t ∈ U) : curveDeriv c ∈ U := by
  have h := curveDeriv_linearMap U.subtype (codRestrict_mem_regularMaps hc hU)
  rw [show c = fun t => U.subtype ⟨c t, hU t⟩ from rfl, h]
  exact Subtype.mem _

theorem lie_mem_regularMaps (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) : S.lie ρ a f ∈ regularMaps S.ring W :=
  curveDeriv_mem (curve_mem hρ a hf) fun _ => mapRep_mem_regularMaps _ hf

theorem lie_add (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {f g : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) (hg : g ∈ regularMaps S.ring W) :
    S.lie ρ a (f + g) = S.lie ρ a f + S.lie ρ a g := by
  rw [lie, lie, lie, ← curveDeriv_add (curve_mem hρ a hf) (curve_mem hρ a hg)]
  congr 1
  funext t
  simp [map_add]

theorem lie_smul (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) (c : ℂ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) : S.lie ρ a (c • f) = c • S.lie ρ a f := by
  rw [lie, lie, ← curveDeriv_smul c (curve_mem hρ a hf)]
  congr 1
  funext t
  simp

@[simp] theorem lie_zero (a : Root n ℓ) : S.lie ρ a (0 : S.Point → W) = 0 := by
  simp [lie]

/-- The action is by derivations of products along equivariant bilinear maps. -/
theorem lie_bilinear (hρ : IsRationalRep R₀ ρ) (hρ' : IsRationalRep R₀ ρ')
    (B : W →ₗ[ℂ] W' →ₗ[ℂ] W'') (hB : ∀ h v w, ρ'' h (B v w) = B (ρ h v) (ρ' h w))
    (a : Root n ℓ) {f : S.Point → W} {g : S.Point → W'} (hf : f ∈ regularMaps S.ring W)
    (hg : g ∈ regularMaps S.ring W') :
    S.lie ρ'' a (fun z => B (f z) (g z)) =
      (fun z => B (S.lie ρ a f z) (g z)) + fun z => B (f z) (S.lie ρ' a g z) := by
  let Bp : (S.Point → W) →ₗ[ℂ] (S.Point → W') →ₗ[ℂ] (S.Point → W'') :=
    LinearMap.mk₂ ℂ (fun f g z => B (f z) (g z))
      (fun f f' g => funext fun z => by simp) (fun c f g => funext fun z => by simp)
      (fun f g g' => funext fun z => by simp) (fun c f g => funext fun z => by simp)
  have h := curveDeriv_bilinear Bp (curve_mem hρ a hf) (curve_mem hρ' a hg)
  rw [rootSubgroup_zero, map_one, map_one] at h
  calc S.lie ρ'' a (fun z => B (f z) (g z))
      = curveDeriv fun t => Bp (S.mapRep ρ (rootSubgroup a t) f)
          (S.mapRep ρ' (rootSubgroup a t) g) := by
        rw [lie]
        congr 1
        funext t z
        simp [Bp, hB]
    _ = _ := h

/-- The action commutes with equivariant linear maps. -/
theorem lie_linearMap (hρ : IsRationalRep R₀ ρ) (L : W →ₗ[ℂ] W')
    (hL : ∀ h v, L (ρ h v) = ρ' h (L v)) (a : Root n ℓ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) :
    S.lie ρ' a (fun z => L (f z)) = fun z => L (S.lie ρ a f z) := by
  have h := curveDeriv_linearMap (LinearMap.pi fun z => L.comp (LinearMap.proj z) :
    (S.Point → W) →ₗ[ℂ] (S.Point → W')) (curve_mem hρ a hf)
  calc S.lie ρ' a (fun z => L (f z))
      = curveDeriv fun t => (LinearMap.pi fun z => L.comp (LinearMap.proj z) :
          (S.Point → W) →ₗ[ℂ] (S.Point → W')) (S.mapRep ρ (rootSubgroup a t) f) := by
        rw [lie]
        congr 1
        funext t z
        simp [hL]
    _ = _ := h

/-- The finite sums of regular maps commute with the action. -/
theorem lie_sum (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {α : Type*} (s : Finset α)
    (f : α → S.Point → W) (hf : ∀ i ∈ s, f i ∈ regularMaps S.ring W) :
    S.lie ρ a (∑ i ∈ s, f i) = ∑ i ∈ s, S.lie ρ a (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      lie_add hρ a (hf i (Finset.mem_insert_self i s))
        (Submodule.sum_mem _ fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

end BorelSpace

namespace Forms

variable {I : Type*} [LinearOrder I] {Z : Type*} {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']

/-- Left multiplication by the generator `ξ_a`. -/
def ext (a : I) (m : Finset I → Z → V) : Finset I → Z → V :=
  mul (LinearMap.lsmul ℂ V) LinearMap.id (single {a} fun _ => (1 : ℂ)) m

/-- The odd derivation that removes the generator `ξ_a` from the left. -/
def int (a : I) (m : Finset I → Z → V) : Finset I → Z → V :=
  fun S z => if a ∈ S then 0 else shuffle {a} S • m (insert a S) z

theorem ext_add (a : I) (m m' : Finset I → Z → V) : ext a (m + m') = ext a m + ext a m' :=
  mul_add _ _ _ _ _

theorem ext_smul (a : I) (c : ℂ) (m : Finset I → Z → V) : ext a (c • m) = c • ext a m :=
  mul_smul_const _ _ _ _ _

theorem int_add (a : I) (m m' : Finset I → Z → V) : int a (m + m') = int a m + int a m' := by
  funext S z
  by_cases h : a ∈ S <;> simp [int, h]

theorem int_smul (a : I) (c : ℂ) (m : Finset I → Z → V) : int a (c • m) = c • int a m := by
  funext S z
  by_cases h : a ∈ S <;> simp [int, h, smul_comm c]

theorem id_pow (k : ℕ) (v : V) : ((LinearMap.id : V →ₗ[ℂ] V) ^ k) v = v := by
  rw [show (LinearMap.id : V →ₗ[ℂ] V) = 1 from rfl, one_pow, Module.End.one_apply]

theorem ext_single (a : I) (A : Finset I) (f : Z → V) :
    ext a (single A f) = if a ∈ A then 0 else single ({a} ∪ A) (shuffle {a} A • f) := by
  rw [ext, mul_single]
  by_cases h : a ∈ A
  · rw [if_neg (by simpa using h), if_pos h]
  · rw [if_pos (by simpa using h), if_neg h]
    congr 1
    funext z
    simp

theorem int_single (a : I) (A : Finset I) (f : Z → V) :
    int a (single A f) =
      if a ∈ A then single (A.erase a) (shuffle {a} (A.erase a) • f) else 0 := by
  funext S z
  by_cases hS : a ∈ S
  · rw [int, if_pos hS]
    split_ifs with h
    · rw [single_apply_ne, Pi.zero_apply]
      rintro rfl
      exact Finset.notMem_erase a A hS
    · rfl
  · rw [int, if_neg hS]
    by_cases hA : insert a S = A
    · subst hA
      rw [if_pos (Finset.mem_insert_self a S), single_apply_self, Finset.erase_insert hS,
        single_apply_self, Pi.smul_apply]
    · rw [single_apply_ne hA, Pi.zero_apply, smul_zero]
      split_ifs with h
      · rw [single_apply_ne, Pi.zero_apply]
        exact fun e => hA (e ▸ Finset.insert_erase h)
      · rfl

variable [Fintype I] (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (σ : V →ₗ[ℂ] V)

theorem pow_succ_apply_of_sq (hσ : ∀ v, σ (σ v) = v) (k : ℕ) (v : V) :
    (σ ^ (k + 1)) (σ v) = (σ ^ k) v := by
  rw [pow_succ, Module.End.mul_apply, hσ]

omit [LinearOrder I] [Fintype I] in
theorem totalSign_add (m m' : Finset I → Z → V) :
    totalSign σ (m + m') = totalSign σ m + totalSign σ m' := by
  funext S z
  simp [totalSign]

omit [Fintype I] in
theorem totalSign_single [Fintype I] (A : Finset I) (f : Z → V) :
    totalSign σ (single A f) = single A fun z => (-1 : ℂ) ^ A.card • σ (f z) := by
  funext S z
  by_cases h : S = A
  · subst h; simp [totalSign, single_apply_self]
  · simp [totalSign, single_apply_ne h]

/-- A generator moves past the left factor into the product. -/
theorem ext_mul (a : I) (x : Finset I → Z → V) (y : Finset I → Z → V') :
    ext a (mul B σ x y) = mul B σ (ext a x) y :=
  (mul_assoc' (LinearMap.lsmul ℂ V) B B (LinearMap.lsmul ℂ V'') LinearMap.id σ σ
    (fun c v w => by simp) (fun c v => by simp) _ x y).symm

/-- A generator moves past the left factor with the sign of its total degree. -/
theorem ext_mul' (hσ : ∀ v, σ (σ v) = v) (a : I) (x : Finset I → Z → V)
    (y : Finset I → Z → V') : ext a (mul B σ x y) = mul B σ (totalSign σ x) (ext a y) := by
  refine eq_of_single (fun x => ext a (mul B σ x y)) (fun x => mul B σ (totalSign σ x) (ext a y))
    (fun _ _ => by rw [add_mul, ext_add]) (fun _ _ => by rw [totalSign_add, add_mul])
    (fun A f => ?_) x
  refine eq_of_single (fun y => ext a (mul B σ (single A f) y))
    (fun y => mul B σ (totalSign σ (single A f)) (ext a y))
    (fun _ _ => by rw [mul_add, ext_add]) (fun _ _ => by rw [ext_add, mul_add]) (fun C g => ?_) y
  have hext0 : ext a (0 : Finset I → Z → V'') = 0 := mul_zero _ _ _
  rw [totalSign_single, mul_single, ext_single a C g]
  by_cases haC : a ∈ C
  · rw [if_pos haC, mul_zero]
    split_ifs
    · rw [ext_single, if_pos (Finset.mem_union_right A haC)]
    · exact hext0
  rw [if_neg haC, mul_single]
  have hd' : Disjoint {a} C := Finset.disjoint_singleton_left.2 haC
  by_cases hd : Disjoint A C
  · rw [if_pos hd, ext_single]
    by_cases haA : a ∈ A
    · rw [if_pos (Finset.mem_union_left C haA),
        if_neg fun h => Finset.disjoint_singleton_right.1 (Finset.disjoint_union_right.1 h).1 haA]
    · have hA : Disjoint A {a} := Finset.disjoint_singleton_right.2 haA
      rw [if_neg (by simp [haA, haC]), if_pos (Finset.disjoint_union_right.2 ⟨hA, hd⟩),
        ← Finset.union_assoc, ← Finset.union_assoc, Finset.union_comm {a} A]
      congr 1
      funext z
      rw [Finset.card_union_of_disjoint hd', Finset.card_singleton, add_comm 1]
      simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_smul,
        pow_succ_apply_of_sq σ hσ]
      congr 1
      rw [shuffle_union_right {a} hd, shuffle_union_right A hd', shuffle_comm hA,
        Finset.card_singleton, mul_one]
      ring
  · rw [if_neg hd, hext0, if_neg fun h => hd (Finset.disjoint_union_right.1 h).2]

/-- The interior product is a derivation. -/
theorem int_mul (c : I) (x : Finset I → Z → V)
    (y : Finset I → Z → V') :
    int c (mul B σ x y) = mul B σ (int c x) y + mul B σ (totalSign σ x) (int c y) := by
  refine eq_of_single (fun x => int c (mul B σ x y))
    (fun x => mul B σ (int c x) y + mul B σ (totalSign σ x) (int c y))
    (fun _ _ => by rw [add_mul, int_add])
    (fun _ _ => by rw [int_add, totalSign_add, add_mul, add_mul, add_add_add_comm])
    (fun A f => ?_) x
  refine eq_of_single (fun y => int c (mul B σ (single A f) y))
    (fun y => mul B σ (int c (single A f)) y + mul B σ (totalSign σ (single A f)) (int c y))
    (fun _ _ => by rw [mul_add, int_add])
    (fun _ _ => by rw [int_add, mul_add, mul_add, add_add_add_comm]) (fun C g => ?_) y
  have hint0 : int c (0 : Finset I → Z → V'') = 0 := by funext S z; simp [int]
  rw [totalSign_single, int_single c A f, int_single c C g, mul_single]
  have hpow : c ∈ C → ∀ v : V, (σ ^ (C.erase c).card) (σ v) = (σ ^ C.card) v := fun hc v => by
    rw [← Finset.card_erase_add_one hc, pow_succ, Module.End.mul_apply]
  by_cases hcA : c ∈ A <;> by_cases hcC : c ∈ C
  · have hA : insert c (A.erase c) = A := Finset.insert_erase hcA
    have hC : insert c (C.erase c) = C := Finset.insert_erase hcC
    rw [if_neg (Finset.not_disjoint_iff.2 ⟨c, hcA, hcC⟩), hint0, if_pos hcA, if_pos hcC,
      mul_single, mul_single]
    by_cases hd : Disjoint (A.erase c) (C.erase c)
    · have h₁ : Disjoint (A.erase c) C := by
        rw [← hC, Finset.disjoint_insert_right]
        exact ⟨Finset.notMem_erase c A, hd⟩
      have h₂ : Disjoint A (C.erase c) := by
        rw [← hA, Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase c C, hd⟩
      have hu : A.erase c ∪ C = A ∪ C.erase c := by
        ext u
        by_cases hu : u = c <;> simp [hu, hcA, hcC]
      rw [if_pos h₁, if_pos h₂, hu]
      funext S z
      by_cases hS : S = A ∪ C.erase c
      · subst hS
        simp only [Pi.add_apply, single_apply_self, map_smul, LinearMap.smul_apply, hpow hcC,
          Pi.smul_apply, smul_smul, Pi.zero_apply, ← add_smul]
        have e₁ : shuffle (A.erase c) C = shuffle (A.erase c) {c} * shuffle (A.erase c) (C.erase c)
            := by
          rw [← shuffle_union_right _ (Finset.disjoint_singleton_left.2 (Finset.notMem_erase c C)),
            ← Finset.insert_eq, hC]
        have e₂ : shuffle A (C.erase c) = shuffle {c} (C.erase c) * shuffle (A.erase c) (C.erase c)
            := by
          rw [← shuffle_union_left (Finset.disjoint_singleton_left.2 (Finset.notMem_erase c A)),
            ← Finset.insert_eq, hA]
        have e₃ := shuffle_comm
          (Finset.disjoint_singleton_right.2 (Finset.notMem_erase c A) : Disjoint (A.erase c) {c})
        rw [← Finset.card_erase_add_one hcA, e₁, e₂, e₃, Finset.card_singleton, mul_one, pow_succ]
        symm
        convert zero_smul ℂ _
        linear_combination
          (-1 : ℂ) ^ (A.erase c).card * shuffle (A.erase c) (C.erase c) *
              shuffle_mul_self (A.erase c) {c} -
            (-1 : ℂ) ^ (A.erase c).card * shuffle (A.erase c) (C.erase c) *
              shuffle_mul_self {c} (C.erase c)
      · simp [single_apply_ne hS]
    · rw [if_neg fun h => hd (h.mono_right (Finset.erase_subset c C)),
        if_neg fun h => hd (h.mono_left (Finset.erase_subset c A)), add_zero]
  · rw [if_pos hcA, if_neg hcC, mul_zero, add_zero, mul_single]
    by_cases hd : Disjoint A C
    · rw [if_pos hd, int_single, if_pos (Finset.mem_union_left C hcA),
        if_pos (hd.mono_left (Finset.erase_subset c A)), Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem hcC]
      congr 1
      funext z
      simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_smul]
      congr 1
      conv_lhs => rw [show shuffle A C = shuffle (insert c (A.erase c)) C by
        rw [Finset.insert_erase hcA], Finset.insert_eq,
        shuffle_union_left (Finset.disjoint_singleton_left.2 (Finset.notMem_erase c A)),
        shuffle_union_right _ (hd.mono_left (Finset.erase_subset c A))]
      calc _ = shuffle {c} (A.erase c) * shuffle (A.erase c) C *
            (shuffle {c} C * shuffle {c} C) := by ring
        _ = _ := by rw [shuffle_mul_self, mul_one, mul_comm]
    · rw [if_neg hd, hint0, if_neg]
      exact fun h => hd (by
        rw [← Finset.insert_erase hcA, Finset.disjoint_insert_left]
        exact ⟨hcC, h⟩)
  · rw [if_neg hcA, if_pos hcC, zero_mul, zero_add, mul_single]
    by_cases hd : Disjoint A C
    · rw [if_pos hd, int_single, if_pos (Finset.mem_union_right A hcC),
        if_pos (hd.mono_right (Finset.erase_subset c C)), Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem hcA]
      congr 1
      funext z
      simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_smul, hpow hcC]
      congr 1
      conv_lhs => rw [show shuffle A C = shuffle A (insert c (C.erase c)) by
        rw [Finset.insert_erase hcC], Finset.insert_eq,
        shuffle_union_right A (Finset.disjoint_singleton_left.2 (Finset.notMem_erase c C)),
        shuffle_union_right _ (hd.mono_right (Finset.erase_subset c C)),
        shuffle_comm (Finset.disjoint_singleton_right.2 hcA), Finset.card_singleton, mul_one]
      calc _ = (-1 : ℂ) ^ A.card * shuffle {c} (C.erase c) * shuffle A (C.erase c) *
            (shuffle A {c} * shuffle A {c}) := by ring
        _ = _ := by rw [shuffle_mul_self, mul_one]; ring
    · rw [if_neg hd, hint0, if_neg]
      exact fun h => hd (by
        rw [← Finset.insert_erase hcC, Finset.disjoint_insert_right]
        exact ⟨hcA, h⟩)
  · rw [if_neg hcA, if_neg hcC, zero_mul, mul_zero, add_zero]
    split_ifs
    · rw [int_single, if_neg (by simp [hcA, hcC])]
    · exact hint0

end Forms

end MatrixFactorization
