import Canon.MatrixFactorization.Equivariant.Differential

/-!
# The Chevalley–Eilenberg differential has square zero

The Lie algebra elements of the roots act on regular maps with the commutation relations of the
nilradicals, so the differential squares to zero on cochains.
-/

noncomputable section

open Matrix

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- Two roots compose when they are in one copy and the column of the first is the row of the
second. -/
def Root.Composes (a b : Root n ℓ) : Prop :=
  a.copy = b.copy ∧ a.col = b.row

instance (a b : Root n ℓ) : Decidable (a.Composes b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The composite of two roots that compose. -/
abbrev Root.comp (a b : Root n ℓ) (h : a.Composes b) : Root n ℓ :=
  Root.mk a.copy a.row b.col (a.row_lt_col.trans (h.2.trans_lt b.row_lt_col))

theorem rootSubgroup_comm (a b : Root n ℓ) (h₁ : ¬a.Composes b) (h₂ : ¬b.Composes a) (s t : ℂ) :
    rootSubgroup (G := G) a s * rootSubgroup b t = rootSubgroup b t * rootSubgroup a s := by
  refine Prod.ext (by simp [rootSubgroup]) (Prod.ext ?_ (by simp [rootSubgroup]))
  funext k
  by_cases hk : a.copy = b.copy
  · by_cases hka : k = a.copy
    · subst hka
      have e₁ : a.col ≠ b.row := fun e => h₁ ⟨hk, e⟩
      have e₂ : b.col ≠ a.row := fun e => h₂ ⟨hk.symm, e⟩
      simp only [rootSubgroup, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, hk, Function.update_self]
      refine Subtype.ext (Units.ext ?_)
      simp only [Subgroup.coe_mul, Units.val_mul, coe_borelTransvection, transvection,
        Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        single_mul_single_of_ne _ _ _ _ e₁, single_mul_single_of_ne _ _ _ _ e₂]
      abel
    · simp [rootSubgroup, hka, Function.update_of_ne (hk ▸ hka : k ≠ b.copy)]
  · by_cases hka : k = a.copy
    · simp [rootSubgroup, Function.update_of_ne (hka ▸ hk : k ≠ b.copy)]
    · simp [rootSubgroup, hka]

theorem rootSubgroup_comm_of_composes (a b : Root n ℓ) (h : a.Composes b) (s t : ℂ) :
    rootSubgroup (G := G) a s * rootSubgroup b t =
      rootSubgroup b t * rootSubgroup a s * rootSubgroup (a.comp b h) (s * t) := by
  refine Prod.ext (by simp [rootSubgroup]) (Prod.ext ?_ (by simp [rootSubgroup]))
  funext k
  by_cases hka : k = a.copy
  · subst hka
    simp only [rootSubgroup, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply,
      h.1, Function.update_self]
    refine Subtype.ext (Units.ext ?_)
    have e₁ : b.col ≠ a.row :=
      ((a.row_lt_col.trans (h.2.trans_lt b.row_lt_col))).ne'
    have e₂ : a.col ≠ a.row := a.row_lt_col.ne'
    simp only [Subgroup.coe_mul, Units.val_mul, coe_borelTransvection, transvection,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    rw [← h.2, show (a.comp b h).row = a.row from rfl, show (a.comp b h).col = b.col from rfl]
    simp only [single_mul_single_same, single_mul_single_of_ne _ _ _ _ e₁,
      single_mul_single_of_ne _ _ _ _ e₂, Matrix.zero_mul, add_zero]
    abel
  · simp [rootSubgroup, hka, Function.update_of_ne (h.1 ▸ hka : k ≠ b.copy)]

namespace BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G n ℓ) W}

/-- The action of a root as a linear map on regular maps. -/
def lieLinear (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) :
    regularMaps S.ring W →ₗ[ℂ] regularMaps S.ring W where
  toFun f := ⟨S.lie ρ a f.1, lie_mem_regularMaps hρ a f.2⟩
  map_add' f g := Subtype.ext (lie_add hρ a f.2 g.2)
  map_smul' c f := Subtype.ext (lie_smul hρ a c f.2)

/-- The derivative of a translate of a curve of regular maps. -/
theorem curveDeriv_mapRep (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ)
    {y : ℂ → regularMaps S.ring W} (hy : y ∈ regularMaps polyRing (regularMaps S.ring W)) :
    curveDeriv (fun t => S.mapRep ρ (rootSubgroup a t) (y t).1) =
      S.lie ρ a (y 0).1 + (curveDeriv y).1 := by
  refine (regularMaps_induction (P := fun y : ℂ → regularMaps S.ring W =>
    y ∈ regularMaps polyRing (regularMaps S.ring W) ∧
      (fun t => S.mapRep ρ (rootSubgroup a t) (y t).1) ∈ regularMaps polyRing (S.Point → W) ∧
      curveDeriv (fun t => S.mapRep ρ (rootSubgroup a t) (y t).1) =
        S.lie ρ a (y 0).1 + (curveDeriv y).1) hy (fun b hb v => ?_) (fun f g hf hg => ?_)).2.2
  · have hv := curve_mem hρ a v.2
    have hb' : b ∈ regularMaps polyRing ℂ := regularMaps_complex.2 hb
    obtain ⟨b', hbd⟩ := exists_hasDerivAt_of_mem_polyRing hb 0
    have e : (fun t => S.mapRep ρ (rootSubgroup a t) (b t • v : regularMaps S.ring W).1) =
        fun t => LinearMap.lsmul ℂ (S.Point → W) (b t) (S.mapRep ρ (rootSubgroup a t) v.1) := by
      funext t
      exact map_smul (S.mapRep ρ (rootSubgroup a t)) (b t) v.1
    refine ⟨smul_vec_mem_regularMaps hb v, ?_, ?_⟩
    · rw [e]; exact bilinear_mem_regularMaps _ hb' hv
    · have hbc : curveDeriv b = b' := by simpa using curveDeriv_smul_vec hbd (1 : ℂ)
      rw [e, curveDeriv_bilinear _ hb' hv, curveDeriv_smul_vec hbd, hbc, rootSubgroup_zero,
        map_one]
      simp only [LinearMap.lsmul_apply, Module.End.one_apply, Submodule.coe_smul]
      rw [lie_smul hρ a _ v.2, add_comm]
      rfl
  · have e : (fun t => S.mapRep ρ (rootSubgroup a t) ((f + g) t).1) =
        (fun t => S.mapRep ρ (rootSubgroup a t) (f t).1) +
          fun t => S.mapRep ρ (rootSubgroup a t) (g t).1 := by
      funext t
      exact map_add (S.mapRep ρ (rootSubgroup a t)) (f t).1 (g t).1
    refine ⟨add_mem hf.1 hg.1, ?_, ?_⟩
    · rw [e]; exact add_mem hf.2.1 hg.2.1
    · rw [e, curveDeriv_add hf.2.1 hg.2.1, hf.2.2, hg.2.2, curveDeriv_add hf.1 hg.1,
        Pi.add_apply, Submodule.coe_add, Submodule.coe_add,
        lie_add hρ a (f 0).2 (g 0).2]
      abel

/-- A curve of translates of a regular map, inside the regular maps. -/
def curve (S : BorelSpace G R₀ n ℓ) (ρ : Representation ℂ (EquivGroup G n ℓ) W) (a : Root n ℓ)
    (f : regularMaps S.ring W) : ℂ → regularMaps S.ring W :=
  fun t => ⟨S.mapRep ρ (rootSubgroup a t) f.1, mapRep_mem_regularMaps _ f.2⟩

theorem curve_mem_regularMaps (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ)
    (f : regularMaps S.ring W) :
    S.curve ρ a f ∈ regularMaps polyRing (regularMaps S.ring W) :=
  codRestrict_mem_regularMaps (curve_mem hρ a f.2) _

theorem coe_curveDeriv_curve (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ)
    (f : regularMaps S.ring W) : (curveDeriv (S.curve ρ a f)).1 = S.lie ρ a f.1 :=
  (curveDeriv_linearMap (regularMaps S.ring W).subtype (curve_mem_regularMaps hρ a f)).symm

/-- The commutator of two roots, given the commutation relation of their subgroups. -/
theorem lie_commutator (hρ : IsRationalRep R₀ ρ) (a b : Root n ℓ)
    (c : Option (Root n ℓ))
    (hc : ∀ s t : ℂ, rootSubgroup (G := G) a s * rootSubgroup b t =
      rootSubgroup b t * rootSubgroup a s * c.elim 1 fun c => rootSubgroup c (s * t))
    {f : S.Point → W} (hf : f ∈ regularMaps S.ring W) :
    S.lie ρ a (S.lie ρ b f) = S.lie ρ b (S.lie ρ a f) + c.elim 0 fun c => S.lie ρ c f := by
  set F : regularMaps S.ring W := ⟨f, hf⟩
  set Xc : S.Point → W := c.elim 0 fun c => S.lie ρ c f with hXc
  have hXcmem : Xc ∈ regularMaps S.ring W := by
    cases c with
    | none => exact Submodule.zero_mem _
    | some c => exact lie_mem_regularMaps hρ c hf
  have inner : ∀ s, S.mapRep ρ (rootSubgroup a s) (S.lie ρ b f) =
      S.lie ρ b (S.mapRep ρ (rootSubgroup a s) f) +
        s • S.mapRep ρ (rootSubgroup a s) Xc := by
    intro s
    have hL : curveDeriv (fun t => S.mapRep ρ (rootSubgroup a s) ((S.curve ρ b F t).1)) =
        S.mapRep ρ (rootSubgroup a s) (S.lie ρ b f) :=
      curveDeriv_linearMap (S.mapRep ρ (rootSubgroup a s)) (curve_mem hρ b hf)
    rw [← hL]
    let L : regularMaps S.ring W →ₗ[ℂ] regularMaps S.ring W :=
      (S.mapRep ρ (rootSubgroup a s)).restrict fun x hx => mapRep_mem_regularMaps _ hx
    let y : ℂ → regularMaps S.ring W := fun t =>
      L (c.elim F fun c => S.curve ρ c F (s * t))
    have hinner : (fun t => c.elim F fun c => S.curve ρ c F (s * t)) ∈
        regularMaps polyRing (regularMaps S.ring W) := by
      cases c with
      | none => exact const_mem_regularMaps F
      | some c =>
        exact comp_mem_regularMaps (R' := polyRing) (fun t : ℂ => s * t) (fun p hp => by
          induction hp using Algebra.adjoin_induction with
          | mem x hx =>
            rw [Set.mem_singleton_iff] at hx; subst hx
            exact polyRing.smul_mem id_mem_polyRing s
          | algebraMap k => exact polyRing.algebraMap_mem k
          | add x y _ _ hx hy => exact polyRing.add_mem hx hy
          | mul x y _ _ hx hy => exact polyRing.mul_mem hx hy) (curve_mem_regularMaps hρ c F)
    have hy : y ∈ regularMaps polyRing (regularMaps S.ring W) :=
      linearMap_comp_mem_regularMaps L hinner
    have e : (fun t => S.mapRep ρ (rootSubgroup a s) ((S.curve ρ b F t).1)) =
        fun t => S.mapRep ρ (rootSubgroup b t) (y t).1 := by
      funext t
      show S.mapRep ρ (rootSubgroup a s) (S.mapRep ρ (rootSubgroup b t) f) = _
      rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, map_mul]
      cases c with
      | none => simp [y, L, F]
      | some c => rfl
    have hy0 : (y 0).1 = S.mapRep ρ (rootSubgroup a s) f := by
      cases c with
      | none => rfl
      | some c => simp [y, L, F, curve, rootSubgroup_zero]
    rw [e, curveDeriv_mapRep hρ b hy, hy0]
    congr 1
    rw [curveDeriv_linearMap L hinner]
    show S.mapRep ρ (rootSubgroup a s) _ = _
    rw [← map_smul]
    congr 1
    cases c with
    | none => simp [hXc]
    | some c =>
      simp only [Option.elim_some, hXc]
      rw [curveDeriv_scale s (curve_mem_regularMaps hρ c F), map_smul, Submodule.subtype_apply,
        coe_curveDeriv_curve hρ]
  have h₁ : S.lie ρ a (S.lie ρ b f) = curveDeriv fun s =>
      (lieLinear hρ b (S.curve ρ a F s)).1 +
        LinearMap.lsmul ℂ (S.Point → W) s (S.mapRep ρ (rootSubgroup a s) Xc) :=
    congrArg curveDeriv (funext inner)
  have hA : (fun s => (lieLinear hρ b (S.curve ρ a F s)).1) ∈ regularMaps polyRing (S.Point → W) :=
    linearMap_comp_mem_regularMaps ((regularMaps S.ring W).subtype.comp (lieLinear hρ b))
      (curve_mem_regularMaps hρ a F)
  have hB : (fun s => LinearMap.lsmul ℂ (S.Point → W) s (S.mapRep ρ (rootSubgroup a s) Xc)) ∈
      regularMaps polyRing (S.Point → W) :=
    bilinear_mem_regularMaps _ (regularMaps_complex.2 id_mem_polyRing) (curve_mem hρ a hXcmem)
  rw [h₁, show (fun s => (lieLinear hρ b (S.curve ρ a F s)).1 +
      LinearMap.lsmul ℂ (S.Point → W) s (S.mapRep ρ (rootSubgroup a s) Xc)) = _ from
      rfl]
  refine (curveDeriv_add hA hB).trans ?_
  congr 1
  · exact (curveDeriv_linearMap ((regularMaps S.ring W).subtype.comp (lieLinear hρ b))
      (curve_mem_regularMaps hρ a F)).trans (congrArg (S.lie ρ b) (coe_curveDeriv_curve hρ a F))
  · rw [curveDeriv_bilinear _ (regularMaps_complex.2 id_mem_polyRing) (curve_mem hρ a hXcmem)]
    have hid : curveDeriv (fun t : ℂ => t) = 1 := by
      simpa using curveDeriv_smul_vec (hasDerivAt_id (0 : ℂ)) (1 : ℂ)
    simp [hid, rootSubgroup_zero]

theorem lie_lie_sub (hρ : IsRationalRep R₀ ρ) (a b : Root n ℓ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) :
    S.lie ρ a (S.lie ρ b f) - S.lie ρ b (S.lie ρ a f) =
      (if h : a.Composes b then S.lie ρ (a.comp b h) f else 0) -
        if h : b.Composes a then S.lie ρ (b.comp a h) f else 0 := by
  have hnot : ∀ {a b : Root n ℓ}, a.Composes b → ¬b.Composes a := fun {a b} h h' =>
    lt_irrefl a.row (a.row_lt_col.trans (h.2.trans_lt (b.row_lt_col.trans_eq h'.2)))
  by_cases h₁ : a.Composes b
  · rw [dif_pos h₁, dif_neg (hnot h₁), lie_commutator hρ a b (some (a.comp b h₁))
      (fun s t => rootSubgroup_comm_of_composes a b h₁ s t) hf]
    simp
  · by_cases h₂ : b.Composes a
    · rw [dif_neg h₁, dif_pos h₂, lie_commutator hρ b a (some (b.comp a h₂))
        (fun s t => rootSubgroup_comm_of_composes b a h₂ s t) hf]
      simp
    · rw [dif_neg h₁, dif_neg h₂, lie_commutator hρ a b none
        (fun s t => by simpa using rootSubgroup_comm a b h₁ h₂ s t) hf]
      simp

end BorelSpace

end MatrixFactorization
