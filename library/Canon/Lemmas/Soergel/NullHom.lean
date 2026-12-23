import Canon.Lemmas.Soergel.Minimal

/-!
# Chain maps up to homotopy between complexes of graded bimodules

This file contains the calculus of chain maps of arbitrary bidegree between complexes of graded
bimodules over a polynomial ring, up to homotopy, in the form needed for obstruction theory.

* `Soergel.BimoduleComplex.IsChainMap M N a b f`: the linear map `f` is a bimodule map of
  bidegree `(a, b)` with `d f = (-1)^b f d`;
* `Soergel.BimoduleComplex.IsNullHtpy M N a b f`: the map `f` is `d h + (-1)^b h d` for a
  bimodule map `h` of bidegree `(a, b - 1)`;
* `Soergel.BimoduleComplex.NullHom M N a b`: every chain map of bidegree `(a, b)` from `M` to `N`
  is null-homotopic, that is, the homology of the complex of homomorphisms from `M` to `N`
  vanishes in bidegree `(a, b)`;
* `Soergel.BimoduleComplex.Contractible M`: the identity of `M` is null-homotopic;
* `Soergel.BimoduleComplex.mcone f hf`: the mapping cone of a chain map of bidegree `(0, 0)`;
* `Soergel.BimoduleComplex.IsHtpyEquivMap M N f`: the map `f` is one of the two chain maps of a
  homotopy equivalence.

The main results are the behaviour of `NullHom` under shifts (`NullHom.shift_left_iff`,
`NullHom.shift_right_iff`), twisted direct sums (`NullHom.twist_left`, `NullHom.twist_right`) and
homotopy equivalences, the lifting lemma for maps out of a mapping cone
(`exists_lift_of_nullHom_mcone`), the characterisation of homotopy equivalences by their cones
(`contractible_mcone_iff`) and the two-out-of-three property (`IsHtpyEquivMap.of_comp_right`,
`IsHtpyEquivMap.of_comp_left`).
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Sign

/-- The sign `(-1)^(b + b')` is the product of the signs `(-1)^b` and `(-1)^b'`. -/
theorem negOnePow_add_cast (b b' : ℤ) :
    (((b + b').negOnePow : ℤ) : k) = ((b.negOnePow : ℤ) : k) * ((b'.negOnePow : ℤ) : k) := by
  rw [Int.negOnePow_add]
  push_cast
  ring

/-- The sign `(-1)^(b - 1)` is the opposite of the sign `(-1)^b`. -/
theorem negOnePow_sub_one_cast (b : ℤ) :
    (((b - 1).negOnePow : ℤ) : k) = -((b.negOnePow : ℤ) : k) := by
  rw [Int.negOnePow_sub, Int.negOnePow_one]
  simp

/-- The sign `(-1)^(b + 1)` is the opposite of the sign `(-1)^b`. -/
theorem negOnePow_add_one_cast (b : ℤ) :
    (((b + 1).negOnePow : ℤ) : k) = -((b.negOnePow : ℤ) : k) := by
  rw [Int.negOnePow_add, Int.negOnePow_one]
  simp

/-- Multiplying twice by the sign `(-1)^b` is the identity. -/
theorem negOnePow_smul_smul {V : Type*} [AddCommGroup V] [Module k V] (b : ℤ) (v : V) :
    ((b.negOnePow : ℤ) : k) • ((b.negOnePow : ℤ) : k) • v = v := by
  rw [smul_smul, negOnePow_mul_self, one_smul]

end Sign

/-- The linear map `f` is a chain map of bidegree `(a, b)` between two complexes of graded
bimodules: a homogeneous bimodule map of that bidegree which commutes with the differentials up
to the sign `(-1)^b`, that is, a cycle of the complex of homomorphisms. -/
structure IsChainMap (M N : BimoduleComplex k n) (a b : ℤ) (f : M.carrier →ₗ[k] N.carrier) :
    Prop extends IsBimodHom M N a b f where
  d_apply : ∀ m, N.d (f m) = ((b.negOnePow : ℤ) : k) • f (M.d m)

/-- The linear map `f` of bidegree `(a, b)` is null-homotopic: it is `d h + (-1)^b h d` for a
homogeneous bimodule map `h` of bidegree `(a, b - 1)`, that is, a boundary of the complex of
homomorphisms. -/
def IsNullHtpy (M N : BimoduleComplex k n) (a b : ℤ) (f : M.carrier →ₗ[k] N.carrier) : Prop :=
  ∃ h : M.carrier →ₗ[k] N.carrier, IsBimodHom M N a (b - 1) h ∧
    ∀ m, f m = N.d (h m) + ((b.negOnePow : ℤ) : k) • h (M.d m)

/-- Every chain map of bidegree `(a, b)` from `M` to `N` is null-homotopic: the complex of
homomorphisms from `M` to `N` has no homology in bidegree `(a, b)`. -/
def NullHom (M N : BimoduleComplex k n) (a b : ℤ) : Prop :=
  ∀ f : M.carrier →ₗ[k] N.carrier, IsChainMap M N a b f → IsNullHtpy M N a b f

/-- A complex of graded bimodules is contractible: its identity map is null-homotopic. -/
def Contractible (M : BimoduleComplex k n) : Prop := IsNullHtpy M M 0 0 LinearMap.id

namespace IsChainMap

variable {M N P : BimoduleComplex k n}

/-- The identity is a chain map of bidegree `(0, 0)`. -/
theorem id (M : BimoduleComplex k n) : IsChainMap M M 0 0 LinearMap.id where
  toIsBimodHom := IsBimodHom.id M
  d_apply m := by simp

/-- The bidegree of a chain map can be rewritten along equalities. -/
theorem congr_deg {a b a' b' : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N a b f)
    (ha : a = a') (hb : b = b') : IsChainMap M N a' b' f := by
  subst ha hb; exact hf

/-- A bimodule map of homological degree zero which commutes with the differentials is a chain
map. -/
theorem of_comm {a : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a 0 f)
    (h : ∀ m, f (M.d m) = N.d (f m)) : IsChainMap M N a 0 f where
  toIsBimodHom := hf
  d_apply m := by simp [h]

/-- A chain map of homological degree zero commutes with the differentials. -/
theorem comm {a : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N a 0 f)
    (m : M.carrier) : f (M.d m) = N.d (f m) := by
  rw [hf.d_apply]; simp

/-- The composite of two chain maps is a chain map, and the bidegrees add. -/
theorem comp {a b a' b' : ℤ} {g : N.carrier →ₗ[k] P.carrier} {f : M.carrier →ₗ[k] N.carrier}
    (hg : IsChainMap N P a' b' g) (hf : IsChainMap M N a b f) :
    IsChainMap M P (a + a') (b + b') (g ∘ₗ f) where
  toIsBimodHom := hg.toIsBimodHom.comp hf.toIsBimodHom
  d_apply m := by
    change P.d (g (f m)) = _ • g (f (M.d m))
    rw [hg.d_apply, hf.d_apply, map_smul, smul_smul, negOnePow_add_cast, mul_comm]

/-- The sum of two chain maps of the same bidegree is a chain map. -/
theorem add {a b : ℤ} {f g : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N a b f)
    (hg : IsChainMap M N a b g) : IsChainMap M N a b (f + g) where
  toIsBimodHom := hf.toIsBimodHom.add hg.toIsBimodHom
  d_apply m := by
    simp only [LinearMap.add_apply, map_add, hf.d_apply, hg.d_apply, smul_add]

/-- A multiple of a chain map by a scalar of the ground ring is a chain map. -/
theorem smul {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (c : k) (hf : IsChainMap M N a b f) :
    IsChainMap M N a b (c • f) where
  toIsBimodHom := hf.toIsBimodHom.smul c
  d_apply m := by
    simp only [LinearMap.smul_apply, map_smul, hf.d_apply, smul_comm c]

/-- The negative of a chain map is a chain map. -/
theorem neg {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N a b f) :
    IsChainMap M N a b (-f) where
  toIsBimodHom := hf.toIsBimodHom.neg
  d_apply m := by
    simp only [LinearMap.neg_apply, map_neg, hf.d_apply, smul_neg]

/-- The difference of two chain maps of the same bidegree is a chain map. -/
theorem sub {a b : ℤ} {f g : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N a b f)
    (hg : IsChainMap M N a b g) : IsChainMap M N a b (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

end IsChainMap

namespace IsNullHtpy

variable {M N P : BimoduleComplex k n}

/-- A null-homotopic map is a chain map. -/
theorem isChainMap {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsNullHtpy M N a b f) :
    IsChainMap M N a b f := by
  obtain ⟨h, hh, hfh⟩ := hf
  have hfeq : f = N.d ∘ₗ h + ((b.negOnePow : ℤ) : k) • (h ∘ₗ M.d) := LinearMap.ext hfh
  refine ⟨?_, fun m => ?_⟩
  · rw [hfeq]
    exact (((IsBimodHom.d N).comp hh).congr_deg (by simp) (by ring)).add
      (((hh.comp (IsBimodHom.d M)).congr_deg (by simp) (by ring)).smul _)
  · rw [hfh, hfh, map_add, map_smul, N.d_d_apply, M.d_d_apply, map_zero, smul_zero, zero_add,
      add_zero]

/-- The zero map is null-homotopic in every bidegree. -/
theorem zero (M N : BimoduleComplex k n) (a b : ℤ) : IsNullHtpy M N a b 0 :=
  ⟨0, IsBimodHom.zero M N a (b - 1), fun m => by simp⟩

/-- The bidegree of a null-homotopic map can be rewritten along equalities. -/
theorem congr_deg {a b a' b' : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsNullHtpy M N a b f)
    (ha : a = a') (hb : b = b') : IsNullHtpy M N a' b' f := by
  subst ha hb; exact hf

/-- The sum of two null-homotopic maps of the same bidegree is null-homotopic. -/
theorem add {a b : ℤ} {f g : M.carrier →ₗ[k] N.carrier} (hf : IsNullHtpy M N a b f)
    (hg : IsNullHtpy M N a b g) : IsNullHtpy M N a b (f + g) := by
  obtain ⟨h, hh, hfh⟩ := hf
  obtain ⟨h', hh', hgh⟩ := hg
  refine ⟨h + h', hh.add hh', fun m => ?_⟩
  simp only [LinearMap.add_apply, map_add, hfh, hgh, smul_add]
  abel

/-- The negative of a null-homotopic map is null-homotopic. -/
theorem neg {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsNullHtpy M N a b f) :
    IsNullHtpy M N a b (-f) := by
  obtain ⟨h, hh, hfh⟩ := hf
  refine ⟨-h, hh.neg, fun m => ?_⟩
  simp only [LinearMap.neg_apply, map_neg, hfh, smul_neg, neg_add]

/-- The difference of two null-homotopic maps of the same bidegree is null-homotopic. -/
theorem sub {a b : ℤ} {f g : M.carrier →ₗ[k] N.carrier} (hf : IsNullHtpy M N a b f)
    (hg : IsNullHtpy M N a b g) : IsNullHtpy M N a b (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- A chain map composed after a null-homotopic map is null-homotopic. -/
theorem comp_left {a b a' b' : ℤ} {g : N.carrier →ₗ[k] P.carrier}
    {f : M.carrier →ₗ[k] N.carrier} (hg : IsChainMap N P a' b' g) (hf : IsNullHtpy M N a b f) :
    IsNullHtpy M P (a + a') (b + b') (g ∘ₗ f) := by
  obtain ⟨h, hh, hfh⟩ := hf
  refine ⟨((b'.negOnePow : ℤ) : k) • (g ∘ₗ h),
    ((hg.toIsBimodHom.comp hh).congr_deg rfl (by ring)).smul _, fun m => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hfh, map_add, map_smul, hg.d_apply,
    smul_smul, negOnePow_add_cast, mul_assoc, negOnePow_mul_self, mul_one, one_smul]

/-- A null-homotopic map composed after a chain map is null-homotopic. -/
theorem comp_right {a b a' b' : ℤ} {g : N.carrier →ₗ[k] P.carrier}
    {f : M.carrier →ₗ[k] N.carrier} (hg : IsNullHtpy N P a' b' g) (hf : IsChainMap M N a b f) :
    IsNullHtpy M P (a + a') (b + b') (g ∘ₗ f) := by
  obtain ⟨h, hh, hgh⟩ := hg
  refine ⟨h ∘ₗ f, (hh.comp hf.toIsBimodHom).congr_deg rfl (by ring), fun m => ?_⟩
  simp only [LinearMap.comp_apply, hgh, hf.d_apply, map_smul, smul_smul, negOnePow_add_cast]
  congr 2
  rw [mul_comm]

end IsNullHtpy

namespace HtpyData

variable {M N : BimoduleComplex k n}

/-- The chain map `M → N` of a homotopy equivalence is a chain map of bidegree `(0, 0)`. -/
theorem isChainMap_f (e : HtpyData M N) : IsChainMap M N 0 0 e.f :=
  IsChainMap.of_comm e.hf e.f_d

/-- The chain map `N → M` of a homotopy equivalence is a chain map of bidegree `(0, 0)`. -/
theorem isChainMap_g (e : HtpyData M N) : IsChainMap N M 0 0 e.g :=
  IsChainMap.of_comm e.hg e.g_d

/-- For a homotopy equivalence with chain maps `f` and `g`, the map `g ∘ f - 1` is
null-homotopic. -/
theorem isNullHtpy_gf (e : HtpyData M N) : IsNullHtpy M M 0 0 (e.g ∘ₗ e.f - LinearMap.id) :=
  ⟨e.h, e.hh.congr_deg rfl (by norm_num), fun m => by simpa using e.gf m⟩

/-- For a homotopy equivalence with chain maps `f` and `g`, the map `f ∘ g - 1` is
null-homotopic. -/
theorem isNullHtpy_fg (e : HtpyData M N) : IsNullHtpy N N 0 0 (e.f ∘ₗ e.g - LinearMap.id) :=
  ⟨e.h', e.hh'.congr_deg rfl (by norm_num), fun m => by simpa using e.fg m⟩

end HtpyData

namespace NullHom

variable {M M' N N' : BimoduleComplex k n}

/-- The bidegree in a vanishing statement can be rewritten along equalities. -/
theorem congr_deg {a b a' b' : ℤ} (h : NullHom M N a b) (ha : a = a') (hb : b = b') :
    NullHom M N a' b' := by
  subst ha hb; exact h

/-- Vanishing of the chain maps up to homotopy is invariant under homotopy equivalence of the
source. -/
theorem of_htpyEquiv_left {a b : ℤ} (e : HtpyEquiv M M') (h : NullHom M N a b) :
    NullHom M' N a b := by
  obtain ⟨e⟩ := e
  intro F hF
  have h1 : IsNullHtpy M N a b (F ∘ₗ e.f) :=
    h _ ((hF.comp e.isChainMap_f).congr_deg (zero_add a) (zero_add b))
  have h2 : IsNullHtpy M' N a b ((F ∘ₗ e.f) ∘ₗ e.g) :=
    (h1.comp_right e.isChainMap_g).congr_deg (zero_add a) (zero_add b)
  have h3 : IsNullHtpy M' N a b (F ∘ₗ (e.f ∘ₗ e.g - LinearMap.id)) :=
    (IsNullHtpy.comp_left hF e.isNullHtpy_fg).congr_deg (zero_add a) (zero_add b)
  have hF' : F = (F ∘ₗ e.f) ∘ₗ e.g - F ∘ₗ (e.f ∘ₗ e.g - LinearMap.id) := by
    ext m; simp
  rw [hF']
  exact h2.sub h3

/-- Vanishing of the chain maps up to homotopy is invariant under homotopy equivalence of the
target. -/
theorem of_htpyEquiv_right {a b : ℤ} (e : HtpyEquiv N N') (h : NullHom M N a b) :
    NullHom M N' a b := by
  obtain ⟨e⟩ := e
  intro F hF
  have h1 : IsNullHtpy M N a b (e.g ∘ₗ F) :=
    h _ ((e.isChainMap_g.comp hF).congr_deg (add_zero a) (add_zero b))
  have h2 : IsNullHtpy M N' a b (e.f ∘ₗ (e.g ∘ₗ F)) :=
    (IsNullHtpy.comp_left e.isChainMap_f h1).congr_deg (add_zero a) (add_zero b)
  have h3 : IsNullHtpy M N' a b ((e.f ∘ₗ e.g - LinearMap.id) ∘ₗ F) :=
    (e.isNullHtpy_fg.comp_right hF).congr_deg (add_zero a) (add_zero b)
  have hF' : F = e.f ∘ₗ (e.g ∘ₗ F) - (e.f ∘ₗ e.g - LinearMap.id) ∘ₗ F := by
    ext m; simp
  rw [hF']
  exact h2.sub h3

/-- Vanishing of the chain maps up to homotopy depends only on the homotopy type of the
source. -/
theorem htpyEquiv_left_iff {a b : ℤ} (e : HtpyEquiv M M') :
    NullHom M N a b ↔ NullHom M' N a b :=
  ⟨of_htpyEquiv_left e, of_htpyEquiv_left e.symm⟩

/-- Vanishing of the chain maps up to homotopy depends only on the homotopy type of the
target. -/
theorem htpyEquiv_right_iff {a b : ℤ} (e : HtpyEquiv N N') :
    NullHom M N a b ↔ NullHom M N' a b :=
  ⟨of_htpyEquiv_right e, of_htpyEquiv_right e.symm⟩

end NullHom

namespace Contractible

variable {M N : BimoduleComplex k n}

/-- Every chain map out of a contractible complex is null-homotopic. -/
theorem nullHom_left (hM : Contractible M) (N : BimoduleComplex k n) (a b : ℤ) :
    NullHom M N a b := by
  intro F hF
  have h := (IsNullHtpy.comp_left hF hM).congr_deg (zero_add a) (zero_add b)
  rwa [LinearMap.comp_id] at h

/-- Every chain map into a contractible complex is null-homotopic. -/
theorem nullHom_right (hN : Contractible N) (M : BimoduleComplex k n) (a b : ℤ) :
    NullHom M N a b := by
  intro F hF
  have h := (IsNullHtpy.comp_right hN hF).congr_deg (add_zero a) (add_zero b)
  rwa [LinearMap.id_comp] at h

/-- A complex all of whose degree-preserving chain endomorphisms are null-homotopic is
contractible. -/
theorem of_nullHom (h : NullHom M M 0 0) : Contractible M := h _ (IsChainMap.id M)

/-- A complex homotopy equivalent to a contractible complex is contractible. -/
theorem of_htpyEquiv (e : HtpyEquiv M N) (hM : Contractible M) : Contractible N :=
  of_nullHom (NullHom.of_htpyEquiv_left e (hM.nullHom_left N 0 0))

end Contractible

section Tensor

variable {M N : BimoduleComplex k n}

/-- The tensor product of two identity maps is the identity. -/
theorem tensorMap_id (M P : BimoduleComplex k n) :
    tensorMap (LinearMap.id : M.carrier →ₗ[k] M.carrier) (LinearMap.id : P.carrier →ₗ[k] P.carrier)
      (fun _ _ => rfl) (fun _ _ => rfl) = LinearMap.id :=
  tensor_ext M P fun _ _ => rfl

/-- Tensoring a chain map on the right with the identity of a fixed complex gives a chain map of
the same bidegree. -/
theorem IsChainMap.tensorRight {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsChainMap M N a b f) (P : BimoduleComplex k n) :
    IsChainMap (M.tensor P) (N.tensor P) a b
      (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl)) where
  toIsBimodHom := (hf.toIsBimodHom.tensorMap (IsBimodHom.id P)).congr_deg (add_zero a)
    (add_zero b)
  d_apply t := by
    induction t using tensor_induction with
    | tmul m p =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq, hf.d_apply,
        hf.toIsBimodHom.sign_apply, smul_tmul, smul_add]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- Tensoring a null-homotopic map on the right with the identity of a fixed complex gives a
null-homotopic map. -/
theorem IsNullHtpy.tensorRight {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsNullHtpy M N a b f) (P : BimoduleComplex k n) :
    IsNullHtpy (M.tensor P) (N.tensor P) a b
      (tensorMap f LinearMap.id hf.isChainMap.xr (fun _ _ => rfl)) := by
  obtain ⟨h, hh, hfh⟩ := hf
  refine ⟨tensorMap h LinearMap.id hh.xr (fun _ _ => rfl),
    (hh.tensorMap (IsBimodHom.id P)).congr_deg (add_zero a) (add_zero (b - 1)), fun t => ?_⟩
  induction t using tensor_induction with
  | tmul m p =>
    simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq, hfh,
      hh.sign_apply, negOnePow_sub_one_cast, smul_tmul, add_tmul, smul_add, neg_smul, neg_tmul]
    abel
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]
    abel

/-- Tensoring a chain map of homological degree zero on the left with the identity of a fixed
complex gives a chain map of the same bidegree. -/
theorem IsChainMap.tensorLeft (P : BimoduleComplex k n) {a : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsChainMap M N a 0 f) :
    IsChainMap (P.tensor M) (P.tensor N) a 0
      (tensorMap LinearMap.id f (fun _ _ => rfl) hf.xl) :=
  IsChainMap.of_comm (((IsBimodHom.id P).tensorMap hf.toIsBimodHom).congr_deg (zero_add a)
    (zero_add 0)) fun t => by
    induction t using tensor_induction with
    | tmul p m =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq, hf.comm]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Tensoring a null-homotopic map of homological degree zero on the left with the identity of a
fixed complex gives a null-homotopic map. -/
theorem IsNullHtpy.tensorLeft (P : BimoduleComplex k n) {a : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsNullHtpy M N a 0 f) :
    IsNullHtpy (P.tensor M) (P.tensor N) a 0
      (tensorMap LinearMap.id f (fun _ _ => rfl) hf.isChainMap.xl) := by
  obtain ⟨h, hh, hfh⟩ := hf
  refine ⟨tensorMap P.sign h (IsBimodHom.sign P).xr hh.xl,
    ((IsBimodHom.sign P).tensorMap hh).congr_deg (zero_add a) (zero_add (0 - 1)), fun t => ?_⟩
  induction t using tensor_induction with
  | tmul p m =>
    simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq, hfh,
      sign_sign_apply, sign_d_apply, neg_tmul, tmul_add, Int.negOnePow_zero,
      Units.val_one, Int.cast_one, one_smul]
    abel
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]
    abel

/-- The tensor product of a contractible complex with any complex on the right is
contractible. -/
theorem Contractible.tensorRight (hM : Contractible M) (P : BimoduleComplex k n) :
    Contractible (M.tensor P) := by
  have h := IsNullHtpy.tensorRight hM P
  rwa [tensorMap_id] at h

end Tensor

section Shift

variable {M N : BimoduleComplex k n}

/-- The identity from a shifted complex to the complex is a chain map of bidegree `(-a, -b)`. -/
theorem isChainMap_unshift (M : BimoduleComplex k n) (a b : ℤ) :
    IsChainMap (M.shift a b) M (-a) (-b) (unshift M a b).toLinearMap where
  toIsBimodHom := isBimodHom_unshift M a b
  d_apply m := by
    rw [LinearEquiv.coe_coe, unshift_d, Int.negOnePow_neg, negOnePow_smul_smul]

/-- The identity from a complex to its shift is a chain map of bidegree `(a, b)`. -/
theorem isChainMap_unshift_symm (M : BimoduleComplex k n) (a b : ℤ) :
    IsChainMap M (M.shift a b) a b (unshift M a b).symm.toLinearMap where
  toIsBimodHom := isBimodHom_unshift_symm M a b
  d_apply m := by
    apply (unshift M a b).injective
    rw [unshift_d, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_smul,
      LinearEquiv.apply_symm_apply]

/-- A linear map composed with the identity from a shift of its source is a chain map of
bidegree `(a, b)` exactly when the map itself is a chain map of bidegree `(a + a', b + b')`. -/
theorem isChainMap_comp_unshift_iff {a b a' b' : ℤ} {f : M.carrier →ₗ[k] N.carrier} :
    IsChainMap (M.shift a' b') N a b (f ∘ₗ (unshift M a' b').toLinearMap) ↔
      IsChainMap M N (a + a') (b + b') f := by
  constructor
  · intro h
    have h' := (h.comp (isChainMap_unshift_symm M a' b')).congr_deg (add_comm a' a)
      (add_comm b' b)
    have e : (f ∘ₗ (unshift M a' b').toLinearMap) ∘ₗ (unshift M a' b').symm.toLinearMap = f :=
      LinearMap.ext fun m => by simp
    rwa [e] at h'
  · intro h
    exact (h.comp (isChainMap_unshift M a' b')).congr_deg (by ring) (by ring)

/-- A linear map composed with the identity from a shift of its source is null-homotopic in
bidegree `(a, b)` exactly when the map itself is null-homotopic in bidegree
`(a + a', b + b')`. -/
theorem isNullHtpy_comp_unshift_iff {a b a' b' : ℤ} {f : M.carrier →ₗ[k] N.carrier} :
    IsNullHtpy (M.shift a' b') N a b (f ∘ₗ (unshift M a' b').toLinearMap) ↔
      IsNullHtpy M N (a + a') (b + b') f := by
  constructor
  · intro h
    have h' := (h.comp_right (isChainMap_unshift_symm M a' b')).congr_deg (add_comm a' a)
      (add_comm b' b)
    have e : (f ∘ₗ (unshift M a' b').toLinearMap) ∘ₗ (unshift M a' b').symm.toLinearMap = f :=
      LinearMap.ext fun m => by simp
    rwa [e] at h'
  · intro h
    exact (h.comp_right (isChainMap_unshift M a' b')).congr_deg (by ring) (by ring)

/-- A linear map composed with the identity into a shift of its target is a chain map of
bidegree `(a, b)` exactly when the map itself is a chain map of bidegree `(a - a', b - b')`. -/
theorem isChainMap_unshift_symm_comp_iff {a b a' b' : ℤ} {f : M.carrier →ₗ[k] N.carrier} :
    IsChainMap M (N.shift a' b') a b ((unshift N a' b').symm.toLinearMap ∘ₗ f) ↔
      IsChainMap M N (a - a') (b - b') f := by
  constructor
  · intro h
    have h' := ((isChainMap_unshift N a' b').comp h).congr_deg (sub_eq_add_neg a a').symm
      (sub_eq_add_neg b b').symm
    have e : (unshift N a' b').toLinearMap ∘ₗ ((unshift N a' b').symm.toLinearMap ∘ₗ f) = f :=
      LinearMap.ext fun m => by simp
    rwa [e] at h'
  · intro h
    exact ((isChainMap_unshift_symm N a' b').comp h).congr_deg (by ring) (by ring)

/-- A linear map composed with the identity into a shift of its target is null-homotopic in
bidegree `(a, b)` exactly when the map itself is null-homotopic in bidegree
`(a - a', b - b')`. -/
theorem isNullHtpy_unshift_symm_comp_iff {a b a' b' : ℤ} {f : M.carrier →ₗ[k] N.carrier} :
    IsNullHtpy M (N.shift a' b') a b ((unshift N a' b').symm.toLinearMap ∘ₗ f) ↔
      IsNullHtpy M N (a - a') (b - b') f := by
  constructor
  · intro h
    have h' := (IsNullHtpy.comp_left (isChainMap_unshift N a' b') h).congr_deg
      (sub_eq_add_neg a a').symm (sub_eq_add_neg b b').symm
    have e : (unshift N a' b').toLinearMap ∘ₗ ((unshift N a' b').symm.toLinearMap ∘ₗ f) = f :=
      LinearMap.ext fun m => by simp
    rwa [e] at h'
  · intro h
    exact (IsNullHtpy.comp_left (isChainMap_unshift_symm N a' b') h).congr_deg (by ring)
      (by ring)

/-- The chain maps of bidegree `(a, b)` out of a shifted complex are all null-homotopic exactly
when those of bidegree `(a + a', b + b')` out of the complex itself are. -/
theorem NullHom.shift_left_iff {a b a' b' : ℤ} :
    NullHom (M.shift a' b') N a b ↔ NullHom M N (a + a') (b + b') := by
  constructor
  · intro h f hf
    exact isNullHtpy_comp_unshift_iff.1 (h _ (isChainMap_comp_unshift_iff.2 hf))
  · intro h g hg
    have e : g = (g ∘ₗ (unshift M a' b').symm.toLinearMap) ∘ₗ (unshift M a' b').toLinearMap :=
      LinearMap.ext fun m => by simp
    rw [e] at hg ⊢
    exact isNullHtpy_comp_unshift_iff.2 (h _ (isChainMap_comp_unshift_iff.1 hg))

/-- The chain maps of bidegree `(a, b)` into a shifted complex are all null-homotopic exactly
when those of bidegree `(a - a', b - b')` into the complex itself are. -/
theorem NullHom.shift_right_iff {a b a' b' : ℤ} :
    NullHom M (N.shift a' b') a b ↔ NullHom M N (a - a') (b - b') := by
  constructor
  · intro h f hf
    exact isNullHtpy_unshift_symm_comp_iff.1 (h _ (isChainMap_unshift_symm_comp_iff.2 hf))
  · intro h g hg
    have e : g = (unshift N a' b').symm.toLinearMap ∘ₗ ((unshift N a' b').toLinearMap ∘ₗ g) :=
      LinearMap.ext fun m => by simp
    rw [e] at hg ⊢
    exact isNullHtpy_unshift_symm_comp_iff.2 (h _ (isChainMap_unshift_symm_comp_iff.1 hg))

/-- A shift of a contractible complex is contractible. -/
theorem Contractible.shift (hM : Contractible M) (a b : ℤ) : Contractible (M.shift a b) :=
  Contractible.of_nullHom (NullHom.shift_left_iff.2 (hM.nullHom_left _ _ _))

end Shift

namespace twist

variable {A B : BimoduleComplex k n} {φ : TwistMap A B}

/-- An element of a twisted direct sum is the sum of its two components. -/
theorem inl_fst_add_inr_snd (u : (twist A B φ).carrier) : inl (fst u) + inr (snd u) = u := by
  refine ext ?_ ?_
  · rw [map_add, fst_inl, fst_inr, add_zero]
  · rw [map_add, snd_inl, snd_inr, zero_add]

/-- The differential of a twisted direct sum on the first summand: `d (x, 0) = (d x, φ x)`. -/
theorem d_inl (x : A.carrier) :
    (twist A B φ).d (inl x) = inl (A.d x) + inr (φ.toFun x) := by
  refine ext ?_ ?_
  · rw [fst_d, map_add, fst_inl, fst_inl, fst_inr, add_zero]
  · rw [snd_d, map_add, fst_inl, snd_inl, snd_inl, snd_inr, map_zero, add_zero, zero_add]

/-- The differential of a twisted direct sum on the second summand: `d (0, y) = (0, d y)`. -/
theorem d_inr (y : B.carrier) : (twist A B φ).d (inr y) = inr (B.d y) := by
  refine ext ?_ ?_
  · rw [fst_d, fst_inr, fst_inr, map_zero]
  · rw [snd_d, fst_inr, snd_inr, snd_inr, map_zero, zero_add]

/-- The projection of a twisted direct sum onto its first summand is a chain map. -/
theorem fst_isChainMap : IsChainMap (twist A B φ) A 0 0 fst :=
  IsChainMap.of_comm fst_isBimodHom fun u => fst_d u

/-- The inclusion of the second summand of a twisted direct sum is a chain map. -/
theorem inr_isChainMap : IsChainMap B (twist A B φ) 0 0 inr :=
  IsChainMap.of_comm inr_isBimodHom fun y => (d_inr y).symm

end twist

section Twist

variable {A B T : BimoduleComplex k n}

/-- If all chain maps of bidegree `(a, b)` out of the two summands of a twisted direct sum are
null-homotopic, then so are all chain maps of that bidegree out of the twisted direct sum. -/
theorem NullHom.twist_left (φ : TwistMap A B) {a b : ℤ} (hA : NullHom A T a b)
    (hB : NullHom B T a b) : NullHom (twist A B φ) T a b := by
  intro F hF
  obtain ⟨hB', hhB, hBeq⟩ := hB (F ∘ₗ twist.inr)
    ((hF.comp twist.inr_isChainMap).congr_deg (zero_add a) (zero_add b))
  have hG : IsChainMap A T a b
      (F ∘ₗ twist.inl - ((b.negOnePow : ℤ) : k) • (hB' ∘ₗ φ.toFun)) := by
    refine ⟨((hF.toIsBimodHom.comp twist.inl_isBimodHom).congr_deg (zero_add a) (zero_add b)).sub
      (((hhB.comp φ.isBimodHom).congr_deg (zero_add a) (by ring)).smul _), fun x => ?_⟩
    have h1 := hF.d_apply (twist.inl x)
    rw [twist.d_inl, map_add] at h1
    have h2 := hBeq (φ.toFun x)
    have h4 : φ.toFun (A.d x) = -B.d (φ.toFun x) := eq_neg_of_add_eq_zero_left (φ.anti x)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sub,
      map_smul] at h2 ⊢
    rw [h1, h2, h4]
    simp only [map_neg, smul_add, smul_sub, smul_neg, negOnePow_smul_smul]
    abel
  obtain ⟨hA', hhA, hAeq⟩ := hA _ hG
  refine ⟨hA' ∘ₗ twist.fst + hB' ∘ₗ twist.snd,
    ((hhA.comp twist.fst_isBimodHom).congr_deg (zero_add a) (zero_add _)).add
      ((hhB.comp twist.snd_isBimodHom).congr_deg (zero_add a) (zero_add _)), fun u => ?_⟩
  have h1 := hAeq (twist.fst u)
  have h2 := hBeq (twist.snd u)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1 h2
  conv_lhs => rw [← twist.inl_fst_add_inr_snd u, map_add, h2, eq_add_of_sub_eq h1]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, twist.fst_d, twist.snd_d,
    smul_add]
  abel

/-- If all chain maps of bidegree `(a, b)` into the two summands of a twisted direct sum are
null-homotopic, then so are all chain maps of that bidegree into the twisted direct sum. -/
theorem NullHom.twist_right (φ : TwistMap A B) {a b : ℤ} (hA : NullHom T A a b)
    (hB : NullHom T B a b) : NullHom T (twist A B φ) a b := by
  intro F hF
  obtain ⟨hA', hhA, hAeq⟩ := hA (twist.fst ∘ₗ F)
    ((twist.fst_isChainMap.comp hF).congr_deg (add_zero a) (add_zero b))
  have hG : IsChainMap T B a b (twist.snd ∘ₗ F - φ.toFun ∘ₗ hA') := by
    refine ⟨((twist.snd_isBimodHom.comp hF.toIsBimodHom).congr_deg (add_zero a) (add_zero b)).sub
      ((φ.isBimodHom.comp hhA).congr_deg (add_zero a) (by ring)), fun t => ?_⟩
    have h1 := congrArg twist.snd (hF.d_apply t)
    rw [twist.snd_d, map_smul] at h1
    have h2 := hAeq t
    have h3 := hAeq (T.d t)
    have h4 : φ.toFun (A.d (hA' t)) = -B.d (φ.toFun (hA' t)) :=
      eq_neg_of_add_eq_zero_left (φ.anti (hA' t))
    simp only [LinearMap.comp_apply, T.d_d_apply, map_zero, smul_zero, add_zero] at h2 h3
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, smul_sub]
    rw [h2, map_add, map_smul, h4] at h1
    linear_combination (norm := module) h1
  obtain ⟨hB', hhB, hBeq⟩ := hB _ hG
  refine ⟨twist.inl ∘ₗ hA' + twist.inr ∘ₗ hB',
    ((twist.inl_isBimodHom.comp hhA).congr_deg (add_zero a) (add_zero _)).add
      ((twist.inr_isBimodHom.comp hhB).congr_deg (add_zero a) (add_zero _)), fun t => ?_⟩
  have h1 := hAeq t
  have h2 := hBeq t
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h1 h2
  refine twist.ext ?_ ?_
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_smul, twist.fst_d,
      twist.fst_inl, twist.fst_inr, add_zero, map_zero]
    exact h1
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_smul, twist.snd_d,
      twist.fst_inl, twist.fst_inr, twist.snd_inl, twist.snd_inr, add_zero, zero_add, map_zero]
    linear_combination (norm := module) h2

/-- A twisted direct sum of two contractible complexes is contractible. -/
theorem Contractible.twist (φ : TwistMap A B) (hA : Contractible A) (hB : Contractible B) :
    Contractible (twist A B φ) :=
  Contractible.of_nullHom (NullHom.twist_left φ (hA.nullHom_left _ 0 0) (hB.nullHom_left _ 0 0))

end Twist

section MappingCone

variable {M N T : BimoduleComplex k n}

/-- A chain map `f : M → N` of bidegree `(0, 0)`, regarded as a twisting map from the shift of
`M` by one step down in homological degree to `N`. -/
def IsChainMap.twistMap {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N 0 0 f) :
    TwistMap (M.shift 0 (-1)) N where
  toFun := f ∘ₗ (unshift M 0 (-1)).toLinearMap
  isBimodHom := (hf.toIsBimodHom.comp (isBimodHom_unshift M 0 (-1))).congr_deg (by norm_num)
    (by norm_num)
  anti m := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, unshift_d, map_smul,
      ← hf.comm]
    simp

/-- The mapping cone of a chain map `f : M → N` of bidegree `(0, 0)`: the direct sum of `M`,
moved one step down in homological degree, and `N`, with differential
`(x, y) ↦ (-d x, f x + d y)`. -/
def mcone (f : M.carrier →ₗ[k] N.carrier) (hf : IsChainMap M N 0 0 f) : BimoduleComplex k n :=
  twist (M.shift 0 (-1)) N hf.twistMap

namespace mcone

variable {f : M.carrier →ₗ[k] N.carrier} {hf : IsChainMap M N 0 0 f}

/-- The projection of a mapping cone onto the source of the map. -/
def fst : (mcone f hf).carrier →ₗ[k] M.carrier :=
  (unshift M 0 (-1)).toLinearMap ∘ₗ twist.fst

/-- The projection of a mapping cone onto the target of the map. -/
def snd : (mcone f hf).carrier →ₗ[k] N.carrier := twist.snd

/-- The inclusion of the source of the map into a mapping cone. -/
def inl : M.carrier →ₗ[k] (mcone f hf).carrier :=
  twist.inl ∘ₗ (unshift M 0 (-1)).symm.toLinearMap

/-- The inclusion of the target of the map into a mapping cone. -/
def inr : N.carrier →ₗ[k] (mcone f hf).carrier := twist.inr

/-- Two elements of a mapping cone with the same two components are equal. -/
theorem ext {u v : (mcone f hf).carrier} (h1 : fst u = fst v) (h2 : snd u = snd v) : u = v :=
  Prod.ext h1 h2

/-- The first component of an element of the source is that element. -/
@[simp]
theorem fst_inl (x : M.carrier) : fst (inl x : (mcone f hf).carrier) = x := rfl

/-- The first component of an element of the target is zero. -/
@[simp]
theorem fst_inr (y : N.carrier) : fst (inr y : (mcone f hf).carrier) = 0 := rfl

/-- The second component of an element of the source is zero. -/
@[simp]
theorem snd_inl (x : M.carrier) : snd (inl x : (mcone f hf).carrier) = 0 := rfl

/-- The second component of an element of the target is that element. -/
@[simp]
theorem snd_inr (y : N.carrier) : snd (inr y : (mcone f hf).carrier) = y := rfl

/-- The first component of the differential of a mapping cone is `-d x`. -/
theorem fst_d (u : (mcone f hf).carrier) : fst ((mcone f hf).d u) = -M.d (fst u) := by
  have h : fst ((mcone f hf).d u) =
      unshift M 0 (-1) ((M.shift 0 (-1)).d (twist.fst u)) := rfl
  rw [h, unshift_d, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_smul, one_smul]
  rfl

/-- The second component of the differential of a mapping cone is `f x + d y`. -/
theorem snd_d (u : (mcone f hf).carrier) :
    snd ((mcone f hf).d u) = f (fst u) + N.d (snd u) := rfl

/-- The differential of a mapping cone on the source: `d (x, 0) = (-d x, f x)`. -/
theorem d_inl (x : M.carrier) : (mcone f hf).d (inl x) = -inl (M.d x) + inr (f x) := by
  refine ext ?_ ?_
  · rw [fst_d, map_add, map_neg, fst_inl, fst_inl, fst_inr, add_zero]
  · rw [snd_d, map_add, map_neg, fst_inl, snd_inl, snd_inl, snd_inr, map_zero, add_zero,
      neg_zero, zero_add]

/-- The differential of a mapping cone on the target: `d (0, y) = (0, d y)`. -/
theorem d_inr (y : N.carrier) : (mcone f hf).d (inr y) = inr (N.d y) := by
  refine ext ?_ ?_
  · rw [fst_d, fst_inr, fst_inr, map_zero, neg_zero]
  · rw [snd_d, fst_inr, snd_inr, snd_inr, map_zero, zero_add]

/-- The projection of a mapping cone onto the source of the map is a bimodule map of bidegree
`(0, 1)`. -/
theorem fst_isBimodHom : IsBimodHom (mcone f hf) M 0 1 (fst : (mcone f hf).carrier →ₗ[k] _) :=
  ((isBimodHom_unshift M 0 (-1)).comp twist.fst_isBimodHom).congr_deg (by norm_num)
    (by norm_num)

/-- The projection of a mapping cone onto the target of the map is a bimodule map of bidegree
`(0, 0)`. -/
theorem snd_isBimodHom : IsBimodHom (mcone f hf) N 0 0 (snd : (mcone f hf).carrier →ₗ[k] _) :=
  twist.snd_isBimodHom

/-- The inclusion of the source of the map into a mapping cone is a bimodule map of bidegree
`(0, -1)`. -/
theorem inl_isBimodHom : IsBimodHom M (mcone f hf) 0 (-1) (inl : _ →ₗ[k] (mcone f hf).carrier) :=
  (twist.inl_isBimodHom.comp (isBimodHom_unshift_symm M 0 (-1))).congr_deg (by norm_num)
    (by norm_num)

/-- The inclusion of the target of the map into a mapping cone is a bimodule map of bidegree
`(0, 0)`. -/
theorem inr_isBimodHom : IsBimodHom N (mcone f hf) 0 0 (inr : _ →ₗ[k] (mcone f hf).carrier) :=
  twist.inr_isBimodHom

/-- The projection of a mapping cone onto the source of the map is a chain map of bidegree
`(0, 1)`. -/
theorem fst_isChainMap : IsChainMap (mcone f hf) M 0 1 (fst : (mcone f hf).carrier →ₗ[k] _) where
  toIsBimodHom := fst_isBimodHom
  d_apply u := by rw [fst_d]; simp

end mcone

/-- Lifting along a map: let `f : M → N` be a chain map of bidegree `(0, 0)` and `g : M → T` a
chain map of bidegree `(a, b)`. If every chain map of bidegree `(a, b + 1)` from the mapping cone
of `f` to `T` is null-homotopic, then `g` factors through `f` up to homotopy. -/
theorem exists_lift_of_nullHom_mcone {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsChainMap M N 0 0 f) {a b : ℤ} {g : M.carrier →ₗ[k] T.carrier}
    (hg : IsChainMap M T a b g) (h : NullHom (mcone f hf) T a (b + 1)) :
    ∃ g' : N.carrier →ₗ[k] T.carrier, IsChainMap N T a b g' ∧
      IsNullHtpy M T a b (g' ∘ₗ f - g) := by
  have hG : IsChainMap (mcone f hf) T a (b + 1) (g ∘ₗ mcone.fst) :=
    (hg.comp mcone.fst_isChainMap).congr_deg (zero_add a) (add_comm 1 b)
  obtain ⟨H, hH, hHeq⟩ := h _ hG
  have hH' : IsBimodHom (mcone f hf) T a b H := hH.congr_deg rfl (by ring)
  refine ⟨(((b + 1).negOnePow : ℤ) : k) • (H ∘ₗ mcone.inr), IsChainMap.smul _
    ⟨(hH'.comp mcone.inr_isBimodHom).congr_deg (zero_add a) (zero_add b), fun y => ?_⟩,
    -(H ∘ₗ mcone.inl),
    ((hH'.comp mcone.inl_isBimodHom).congr_deg (zero_add a) (by ring)).neg, fun x => ?_⟩
  · have h1 := hHeq (mcone.inr y)
    simp only [LinearMap.comp_apply, mcone.fst_inr, map_zero, mcone.d_inr,
      negOnePow_add_one_cast, neg_smul] at h1
    simp only [LinearMap.comp_apply]
    linear_combination (norm := module) -h1
  · have h1 := hHeq (mcone.inl x)
    simp only [LinearMap.comp_apply, mcone.fst_inl, mcone.d_inl, map_add, map_neg,
      negOnePow_add_one_cast] at h1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, map_neg, negOnePow_add_one_cast]
    linear_combination (norm := module) -h1

end MappingCone

/-- The linear map `f` is a homotopy equivalence from `M` to `N`: it is the chain map `M → N` of
the data of a homotopy equivalence. -/
def IsHtpyEquivMap (M N : BimoduleComplex k n) (f : M.carrier →ₗ[k] N.carrier) : Prop :=
  ∃ e : HtpyData M N, e.f = f

namespace IsHtpyEquivMap

variable {M N P : BimoduleComplex k n}

/-- A homotopy equivalence is a chain map of bidegree `(0, 0)`. -/
theorem isChainMap {f : M.carrier →ₗ[k] N.carrier} (h : IsHtpyEquivMap M N f) :
    IsChainMap M N 0 0 f := by
  obtain ⟨e, rfl⟩ := h
  exact e.isChainMap_f

/-- The identity is a homotopy equivalence. -/
theorem refl (M : BimoduleComplex k n) : IsHtpyEquivMap M M LinearMap.id :=
  ⟨HtpyData.refl M, rfl⟩

/-- The composite of two homotopy equivalences is a homotopy equivalence. -/
theorem comp {g : N.carrier →ₗ[k] P.carrier} {f : M.carrier →ₗ[k] N.carrier}
    (hg : IsHtpyEquivMap N P g) (hf : IsHtpyEquivMap M N f) : IsHtpyEquivMap M P (g ∘ₗ f) := by
  obtain ⟨e, rfl⟩ := hf
  obtain ⟨e', rfl⟩ := hg
  exact ⟨e.trans e', rfl⟩

/-- A map homotopic to a homotopy equivalence is a homotopy equivalence. -/
theorem of_isNullHtpy_sub {f f' : M.carrier →ₗ[k] N.carrier} (hf : IsHtpyEquivMap M N f)
    (h : IsNullHtpy M N 0 0 (f' - f)) : IsHtpyEquivMap M N f' := by
  obtain ⟨e, rfl⟩ := hf
  have hf' : IsChainMap M N 0 0 f' := by
    have := h.isChainMap.add e.isChainMap_f
    rwa [sub_add_cancel] at this
  obtain ⟨s, hs, hseq⟩ := h
  have hs' : IsBimodHom M N 0 (-1) s := hs.congr_deg rfl (by norm_num)
  have hseq' : ∀ m, f' m - e.f m = N.d (s m) + s (M.d m) := fun m => by simpa using hseq m
  refine ⟨{ f := f'
            g := e.g
            h := e.h + e.g ∘ₗ s
            h' := e.h' + s ∘ₗ e.g
            hf := hf'.toIsBimodHom
            hg := e.hg
            hh := e.hh.add ((e.hg.comp hs').congr_deg (by norm_num) (by norm_num))
            hh' := e.hh'.add ((hs'.comp e.hg).congr_deg (by norm_num) (by norm_num))
            f_d := hf'.comm
            g_d := e.g_d
            gf := fun m => ?_
            fg := fun m => ?_ }, rfl⟩
  · have h1 := e.gf m
    have h2 := congrArg e.g (hseq' m)
    simp only [map_sub, map_add, e.g_d] at h2
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    linear_combination (norm := module) h1 + h2
  · have h1 := e.fg m
    have h2 := hseq' (e.g m)
    rw [← e.g_d] at h2
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    linear_combination (norm := module) h1 + h2

/-- Two out of three: if `v` and `u ∘ v` are homotopy equivalences and `u` is a chain map, then
`u` is a homotopy equivalence. -/
theorem of_comp_right {u : N.carrier →ₗ[k] P.carrier} {v : M.carrier →ₗ[k] N.carrier}
    (hu : IsChainMap N P 0 0 u) (hv : IsHtpyEquivMap M N v)
    (huv : IsHtpyEquivMap M P (u ∘ₗ v)) : IsHtpyEquivMap N P u := by
  obtain ⟨e, rfl⟩ := hv
  have h1 : IsHtpyEquivMap N P ((u ∘ₗ e.f) ∘ₗ e.g) := huv.comp ⟨e.symm, rfl⟩
  refine h1.of_isNullHtpy_sub ?_
  have h2 : IsNullHtpy N P 0 0 (u ∘ₗ (e.f ∘ₗ e.g - LinearMap.id)) :=
    (IsNullHtpy.comp_left hu e.isNullHtpy_fg).congr_deg (add_zero 0) (add_zero 0)
  have h3 : u - (u ∘ₗ e.f) ∘ₗ e.g = -(u ∘ₗ (e.f ∘ₗ e.g - LinearMap.id)) :=
    LinearMap.ext fun m => by simp
  rw [h3]
  exact h2.neg

/-- Two out of three: if `u` and `u ∘ v` are homotopy equivalences and `v` is a chain map, then
`v` is a homotopy equivalence. -/
theorem of_comp_left {u : N.carrier →ₗ[k] P.carrier} {v : M.carrier →ₗ[k] N.carrier}
    (hv : IsChainMap M N 0 0 v) (hu : IsHtpyEquivMap N P u)
    (huv : IsHtpyEquivMap M P (u ∘ₗ v)) : IsHtpyEquivMap M N v := by
  obtain ⟨e, rfl⟩ := hu
  have h1 : IsHtpyEquivMap M N (e.g ∘ₗ (e.f ∘ₗ v)) := IsHtpyEquivMap.comp ⟨e.symm, rfl⟩ huv
  refine h1.of_isNullHtpy_sub ?_
  have h2 : IsNullHtpy M N 0 0 ((e.g ∘ₗ e.f - LinearMap.id) ∘ₗ v) :=
    (e.isNullHtpy_gf.comp_right hv).congr_deg (add_zero 0) (add_zero 0)
  have h3 : v - e.g ∘ₗ (e.f ∘ₗ v) = -((e.g ∘ₗ e.f - LinearMap.id) ∘ₗ v) :=
    LinearMap.ext fun m => by simp
  rw [h3]
  exact h2.neg

/-- Tensoring a homotopy equivalence on the right with the identity of a fixed complex gives a
homotopy equivalence. -/
theorem tensorRight {f : M.carrier →ₗ[k] N.carrier} (hf : IsHtpyEquivMap M N f)
    (P : BimoduleComplex k n) :
    IsHtpyEquivMap (M.tensor P) (N.tensor P)
      (tensorMap f LinearMap.id hf.isChainMap.xr (fun _ _ => rfl)) := by
  obtain ⟨e, rfl⟩ := hf
  exact ⟨e.tensorRight P, rfl⟩

/-- Tensoring a homotopy equivalence on the left with the identity of a fixed complex gives a
homotopy equivalence. -/
theorem tensorLeft (P : BimoduleComplex k n) {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsHtpyEquivMap M N f) :
    IsHtpyEquivMap (P.tensor M) (P.tensor N)
      (tensorMap LinearMap.id f (fun _ _ => rfl) hf.isChainMap.xl) := by
  obtain ⟨e, rfl⟩ := hf
  exact ⟨HtpyData.tensorLeft P e, rfl⟩

end IsHtpyEquivMap

section ConeCriterion

variable {M N : BimoduleComplex k n}

/-- A chain map whose mapping cone is contractible is a homotopy equivalence. -/
theorem IsHtpyEquivMap.of_contractible_mcone {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsChainMap M N 0 0 f) (h : Contractible (mcone f hf)) : IsHtpyEquivMap M N f := by
  obtain ⟨H, hH, hHeq⟩ := h
  have hH' : IsBimodHom (mcone f hf) (mcone f hf) 0 (-1) H := hH.congr_deg rfl (by norm_num)
  have key : ∀ u, u = (mcone f hf).d (H u) + H ((mcone f hf).d u) := fun u => by
    simpa using hHeq u
  refine ⟨{ f := f
            g := mcone.fst ∘ₗ H ∘ₗ mcone.inr
            h := mcone.fst ∘ₗ H ∘ₗ mcone.inl
            h' := -(mcone.snd ∘ₗ H ∘ₗ mcone.inr)
            hf := hf.toIsBimodHom
            hg := (mcone.fst_isBimodHom.comp (hH'.comp mcone.inr_isBimodHom)).congr_deg
              (by norm_num) (by norm_num)
            hh := (mcone.fst_isBimodHom.comp (hH'.comp mcone.inl_isBimodHom)).congr_deg
              (by norm_num) (by norm_num)
            hh' := ((mcone.snd_isBimodHom.comp (hH'.comp mcone.inr_isBimodHom)).congr_deg
              (by norm_num) (by norm_num)).neg
            f_d := hf.comm
            g_d := fun y => ?_
            gf := fun x => ?_
            fg := fun y => ?_ }, rfl⟩
  · have h1 := congrArg mcone.fst (key (mcone.inr y))
    simp only [map_add, mcone.fst_inr, mcone.fst_d, mcone.d_inr] at h1
    simp only [LinearMap.comp_apply]
    linear_combination (norm := module) -h1
  · have h1 := congrArg mcone.fst (key (mcone.inl x))
    simp only [map_add, map_neg, mcone.fst_inl, mcone.fst_d, mcone.d_inl] at h1
    simp only [LinearMap.comp_apply]
    linear_combination (norm := module) -h1
  · have h1 := congrArg mcone.snd (key (mcone.inr y))
    simp only [map_add, mcone.snd_inr, mcone.snd_d, mcone.d_inr] at h1
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg]
    linear_combination (norm := module) -h1

/-- The mapping cone of a homotopy equivalence is contractible. -/
theorem IsHtpyEquivMap.contractible_mcone {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsChainMap M N 0 0 f) (h : IsHtpyEquivMap M N f) : Contractible (mcone f hf) := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨ε, hε⟩ : ∃ ε : M.carrier →ₗ[k] N.carrier, ε = e.f ∘ₗ e.h - e.h' ∘ₗ e.f := ⟨_, rfl⟩
  have hεx : ∀ x, ε x = e.f (e.h x) - e.h' (e.f x) := fun x => by rw [hε]; rfl
  have hεhom : IsBimodHom M N 0 (-1) ε := by
    rw [hε]
    exact ((e.hf.comp e.hh).congr_deg (by norm_num) (by norm_num)).sub
      ((e.hh'.comp e.hf).congr_deg (by norm_num) (by norm_num))
  have hεd : ∀ x, N.d (ε x) + ε (M.d x) = 0 := fun x => by
    have h2 := e.fg (e.f x)
    have h3 := congrArg e.f (e.gf x)
    simp only [map_sub, map_add, e.f_d] at h3
    rw [hεx, hεx, map_sub, e.f_d]
    linear_combination (norm := module) h2 - h3
  have hα : IsBimodHom (mcone e.f hf) M 0 0 (e.h ∘ₗ mcone.fst + e.g ∘ₗ mcone.snd) :=
    ((e.hh.comp mcone.fst_isBimodHom).congr_deg (by norm_num) (by norm_num)).add
      ((e.hg.comp mcone.snd_isBimodHom).congr_deg (by norm_num) (by norm_num))
  have hγ : IsBimodHom (mcone e.f hf) N 0 (-1)
      (ε ∘ₗ e.h ∘ₗ mcone.fst + (e.h' + ε ∘ₗ e.g) ∘ₗ mcone.snd) :=
    ((hεhom.comp (e.hh.comp mcone.fst_isBimodHom)).congr_deg (by norm_num) (by norm_num)).add
      (((e.hh'.add ((hεhom.comp e.hg).congr_deg (by norm_num) (by norm_num))).comp
        mcone.snd_isBimodHom).congr_deg (by norm_num) (by norm_num))
  refine ⟨mcone.inl ∘ₗ (e.h ∘ₗ mcone.fst + e.g ∘ₗ mcone.snd) -
      mcone.inr ∘ₗ (ε ∘ₗ e.h ∘ₗ mcone.fst + (e.h' + ε ∘ₗ e.g) ∘ₗ mcone.snd),
    ((mcone.inl_isBimodHom.comp hα).congr_deg (by norm_num) (by norm_num)).sub
      ((mcone.inr_isBimodHom.comp hγ).congr_deg (by norm_num) (by norm_num)), fun u => ?_⟩
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.id_coe, id_eq, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, map_sub, map_add, map_neg, map_zero, mcone.fst_d, mcone.snd_d,
        mcone.fst_inl, mcone.fst_inr, Int.negOnePow_zero, Units.val_one, Int.cast_one,
        one_smul]
      linear_combination (norm := module) -(e.gf (mcone.fst u)) - e.g_d (mcone.snd u)
    · have F1 := e.fg (mcone.snd u)
      have F2 := hεd (e.g (mcone.snd u))
      have F3 := hεd (e.h (mcone.fst u))
      have F4 := hεx (mcone.fst u)
      have F5 := congrArg ε (e.gf (mcone.fst u))
      have F6 := congrArg ε (e.g_d (mcone.snd u))
      simp only [map_sub, map_add] at F5
      simp only [LinearMap.id_coe, id_eq, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, map_sub, map_add, map_neg, map_zero, mcone.fst_d, mcone.snd_d,
        mcone.fst_inl, mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, Int.negOnePow_zero,
        Units.val_one, Int.cast_one, one_smul]
      linear_combination (norm := module) -F1 + F2 + F3 + F4 + F5 + F6

/-- A chain map of bidegree `(0, 0)` is a homotopy equivalence exactly when its mapping cone is
contractible. -/
theorem contractible_mcone_iff {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N 0 0 f) :
    Contractible (mcone f hf) ↔ IsHtpyEquivMap M N f :=
  ⟨IsHtpyEquivMap.of_contractible_mcone hf, IsHtpyEquivMap.contractible_mcone hf⟩

end ConeCriterion

section ConeTensor

variable {M N : BimoduleComplex k n}

/-- Tensoring a mapping cone on the right with a complex gives the mapping cone of the tensored
map, up to isomorphism. -/
theorem mcone_tensor_htpyEquiv {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N 0 0 f)
    (X : BimoduleComplex k n) :
    HtpyEquiv ((mcone f hf).tensor X)
      (mcone (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl)) (hf.tensorRight X)) := by
  have hIsHom : (M.shift 0 (-1)).IsHom N 1 hf.twistMap.toFun :=
    (isBimodHom_zero_iff_isHom 1 _).1 hf.twistMap.isBimodHom
  have hd : N.d ∘ₗ hf.twistMap.toFun + hf.twistMap.toFun ∘ₗ (M.shift 0 (-1)).d = 0 :=
    LinearMap.ext fun m => by
      have h := hf.twistMap.anti m
      rw [add_comm] at h
      exact h
  exact HtpyEquiv.cone_tensor_twist (X := X) hf.twistMap.toFun hIsHom hd
    (hf.tensorRight X).twistMap (shiftTensorEquiv M X 0 (-1)) (LinearEquiv.refl k _)
    (shiftTensorEquiv_isBimodHom M X 0 (-1)) (IsBimodHom.id _)
    (shiftTensorEquiv_d M X 0 (-1)) (fun _ => rfl) (fun _ _ => rfl)

end ConeTensor

end BimoduleComplex

end Soergel
