import Canon.Lemmas.Subfactor.SectorModel.Factors
import Canon.Lemmas.Sector.Extend
import Canon.Lemmas.Sector.BimoduleMonoidal
import Canon.Lemmas.VonNeumann.TracialAF.SectorExtension
import Canon.Lemmas.VonNeumann.TracialAF.SectorIntertwiner
import Canon.Lemmas.VonNeumann.TracialAF.SectorTensor

/-!
# The extension of the sectors of the model to the closure

Let `S` be an algebraic model of a subfactor (`Subfactor.SectorModel`), realised by tracial data
`T` through a star-isomorphism `π` of `R₀` onto the algebra of `T` that carries the trace. Every
object `c` of the category gives a sector of the dense algebra of `N`, a homomorphism into
matrices that respects adjoints and multiplies the trace by `dim c`; it extends, continuously at
the trace vector, to the von Neumann algebra `N` (`TracialData.exists_sectorExtension`). These
extensions are the extension data (`Subfactor.Sect.Extension`) for the functor of the model to
the sectors of `N₀`: the admissible sectors are the continuous extensions of sectors of the
dense algebra, which contain the unit and are closed under the tensor product, and between
which an intertwining relation passes from the dense algebra to `N`
(`TracialData.IsSectorExtension.mul_eq_mul`).

Everything is done over an algebra `A` with an injective homomorphism `op` onto `N`, a copy of
`N`: for `N` as a subalgebra of `R` see `Canon/Lemmas/Subfactor/SectorModel/BimFunctor.lean`.

## Main definitions

* `Subfactor.Sect.liftHom`: a map of matrices of an algebra `L` that preserves a subalgebra, as
  a homomorphism of the subalgebra into the matrices over it.
* `Subfactor.SectorModel.sector`: the sector of the dense algebra of `N` given by an object.
* `Subfactor.SectorModel.extFun`: its extension to `N`, on operators.
* `Subfactor.SectorModel.extOf`: the extension as a homomorphism of a copy of `N`.
* `Subfactor.SectorModel.IsAdmissible`: the admissible sectors of a copy of `N`.
* `Subfactor.SectorModel.extensionOf`: the extension data over a copy of `N`.
-/

universe w v₁ u₁ v v'

open CategoryTheory MonoidalCategory Matrix
open Filter Topology
open scoped InnerProductSpace

namespace Subfactor

/-! ### Sectors seen through an injective homomorphism

Generalities on a sector of an algebra `A` and an injective homomorphism `op` of `A` into an
algebra `L` (in the application: a subalgebra of operators and its inclusion). -/

namespace Sect

section Lift

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {L : Type*} [Ring L]
  [Algebra k L] (op : A →ₐ[k] L) {J : Type*} [Fintype J] (Ψ : L → Matrix J J L)

/-- A map of `L` into the matrices over `L` that preserves the image of `A` and is linear and
multiplicative on it, as a homomorphism of `A` into the matrices over `A` that need not respect
the unit; `op` is injective. -/
noncomputable def liftHom (hop : Function.Injective op)
    (hmem : ∀ y j l, ∃ a, op a = Ψ (op y) j l)
    (hadd : ∀ y y', Ψ (op y + op y') = Ψ (op y) + Ψ (op y'))
    (hmul : ∀ y y', Ψ (op y * op y') = Ψ (op y) * Ψ (op y'))
    (hsmul : ∀ (z : k) y, Ψ (z • op y) = z • Ψ (op y)) : A →ₙₐ[k] Matrix J J A where
  toFun y := Matrix.of fun j l => Classical.choose (hmem y j l)
  map_smul' z y := by
    refine Matrix.ext fun j l => hop ?_
    show op (Classical.choose (hmem (z • y) j l)) = op (z • Classical.choose (hmem y j l))
    rw [Classical.choose_spec (hmem (z • y) j l), map_smul, map_smul,
      Classical.choose_spec (hmem y j l), hsmul, Matrix.smul_apply]
  map_zero' := by
    refine Matrix.ext fun j l => hop ?_
    show op (Classical.choose (hmem 0 j l)) = op 0
    have h0 : Ψ (op 0) = 0 := by
      have h := hsmul 0 0
      rwa [zero_smul, zero_smul, ← map_zero op] at h
    rw [Classical.choose_spec (hmem 0 j l), h0, map_zero, Matrix.zero_apply]
  map_add' y y' := by
    refine Matrix.ext fun j l => hop ?_
    show op (Classical.choose (hmem (y + y') j l)) =
      op (Classical.choose (hmem y j l) + Classical.choose (hmem y' j l))
    rw [Classical.choose_spec (hmem (y + y') j l), map_add, map_add,
      Classical.choose_spec (hmem y j l), Classical.choose_spec (hmem y' j l), hadd,
      Matrix.add_apply]
  map_mul' y y' := by
    refine Matrix.ext fun j l => hop ?_
    show op (Classical.choose (hmem (y * y') j l)) =
      op (∑ m, Classical.choose (hmem y j m) * Classical.choose (hmem y' m l))
    rw [Classical.choose_spec (hmem (y * y') j l), map_mul, hmul, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, Classical.choose_spec (hmem y j m), Classical.choose_spec (hmem y' m l)]

/-- The images under `op` of the entries of `Subfactor.Sect.liftHom`. -/
theorem liftHom_map (hop : Function.Injective op) (hmem : ∀ y j l, ∃ a, op a = Ψ (op y) j l)
    (hadd : ∀ y y', Ψ (op y + op y') = Ψ (op y) + Ψ (op y'))
    (hmul : ∀ y y', Ψ (op y * op y') = Ψ (op y) * Ψ (op y'))
    (hsmul : ∀ (z : k) y, Ψ (z • op y) = z • Ψ (op y)) (y : A) :
    (liftHom op Ψ hop hmem hadd hmul hsmul y).map op = Ψ (op y) :=
  Matrix.ext fun j l => Classical.choose_spec (hmem y j l)

end Lift

section Through

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {L : Type*} [Ring L]
  [Algebra k L] (op : A →ₐ[k] L)

/-- If the sectors `X` and `Y` of `A` are given, through `op`, by the maps `Ψ` and `Ψ'` of `L`
into matrices over `L`, then their tensor product is given by the composite of `Ψ` and `Ψ'`. -/
theorem tensorObj_map_eq {X Y : Sect k A} {Ψ : L → Matrix X.J X.J L}
    {Ψ' : L → Matrix Y.J Y.J L} (hX : ∀ y, (X.toFun y).map op = Ψ (op y))
    (hY : ∀ y, (Y.toFun y).map op = Ψ' (op y)) (y : A) :
    ((X ⊗ Y).toFun y).map op = Matrix.of fun p q => Ψ' (Ψ (op y) p.1 q.1) p.2 q.2 := by
  refine Matrix.ext fun p q => ?_
  show op (Y.toFun (X.toFun y p.1 q.1) p.2 q.2) = Ψ' (Ψ (op y) p.1 q.1) p.2 q.2
  rw [← hX y]
  exact congrFun (congrFun (hY _) p.2) q.2

/-- An intertwining relation between two sectors of `A` may be checked after the injective
homomorphism `op`. -/
theorem mul_eq_mul_of_map {X Y : Sect k A} (hop : Function.Injective op)
    {Ψ : L → Matrix X.J X.J L} {Ψ' : L → Matrix Y.J Y.J L}
    (hX : ∀ y, (X.toFun y).map op = Ψ (op y)) (hY : ∀ y, (Y.toFun y).map op = Ψ' (op y))
    (M : Matrix Y.J X.J A) (y : A) (h : M.map op * Ψ (op y) = Ψ' (op y) * M.map op) :
    M * X.toFun y = Y.toFun y * M := by
  have h1 : (M * X.toFun y).map op = (Y.toFun y * M).map op := by
    rw [map_algHom_mul, map_algHom_mul, hX, hY, h]
  exact Matrix.ext fun i l => hop (congrFun (congrFun h1 i) l)

/-- An intertwining relation between two sectors of `A`, seen after the homomorphism `op`. -/
theorem map_mul_eq_of_mul_eq {X Y : Sect k A} {Ψ : L → Matrix X.J X.J L}
    {Ψ' : L → Matrix Y.J Y.J L} (hX : ∀ y, (X.toFun y).map op = Ψ (op y))
    (hY : ∀ y, (Y.toFun y).map op = Ψ' (op y)) (M : Matrix Y.J X.J A) (y : A)
    (h : M * X.toFun y = Y.toFun y * M) : M.map op * Ψ (op y) = Ψ' (op y) * M.map op := by
  rw [← hX, ← hY, ← map_algHom_mul, ← map_algHom_mul, h]

end Through

end Sect

namespace SectorModel

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {a : D} [MonObj a] {dim : D → ℝ} (S : SectorModel.{v₁, u₁, v, v'} D a dim)
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : TracialData K) (π : S.R₀ ≃⋆ₐ[ℂ] T.alg)

/-- The element of `N₀` whose image is a given element of the dense algebra of `N`. -/
noncomputable def pre (b : S.dense T π) : S.N₀ :=
  Classical.choose b.2

/-- The image of `Subfactor.SectorModel.pre`. -/
theorem denseHom_pre (b : S.dense T π) : S.denseHom T π (S.pre T π b) = b :=
  Classical.choose_spec b.2

/-- The element of `N₀` with a given image is unique. -/
theorem pre_eq {b : S.dense T π} {x : S.N₀} (h : S.denseHom T π x = b) : S.pre T π b = x :=
  S.denseHom_injective T π ((S.denseHom_pre T π b).trans h.symm)

/-- `Subfactor.SectorModel.pre` is additive. -/
theorem pre_add (b b' : S.dense T π) : S.pre T π (b + b') = S.pre T π b + S.pre T π b' :=
  S.pre_eq T π (by rw [map_add, denseHom_pre, denseHom_pre]; rfl)

/-- `Subfactor.SectorModel.pre` sends zero to zero. -/
theorem pre_zero : S.pre T π 0 = 0 :=
  S.pre_eq T π (by rw [map_zero]; rfl)

/-- `Subfactor.SectorModel.pre` is homogeneous. -/
theorem pre_smul (z : ℂ) (b : S.dense T π) : S.pre T π (z • b) = z • S.pre T π b :=
  S.pre_eq T π (by rw [map_smul, denseHom_pre]; rfl)

/-- `Subfactor.SectorModel.pre` is multiplicative. -/
theorem pre_mul (b b' : S.dense T π) : S.pre T π (b * b') = S.pre T π b * S.pre T π b' :=
  S.pre_eq T π (by rw [map_mul, denseHom_pre, denseHom_pre]; rfl)

/-- `Subfactor.SectorModel.pre` respects adjoints. -/
theorem pre_star (b : S.dense T π) : S.pre T π (star b) = star (S.pre T π b) :=
  S.pre_eq T π (by rw [map_star, denseHom_pre]; rfl)

/-- The sector of the dense algebra of `N` given by an object of `D`: the homomorphism of the
sector of the object, carried from `N₀` to its image. -/
noncomputable def sector (c : D) :
    S.dense T π →⋆ₙₐ[ℂ] Matrix (S.Φ.obj c).J (S.Φ.obj c).J T.alg where
  toFun b := ((S.Φ.obj c).toFun (S.pre T π b)).map (S.denseHom T π)
  map_smul' z b := by
    refine Matrix.ext fun j k => ?_
    show S.denseHom T π ((S.Φ.obj c).toFun (S.pre T π (z • b)) j k) =
      z • S.denseHom T π ((S.Φ.obj c).toFun (S.pre T π b) j k)
    rw [pre_smul, map_smul, Matrix.smul_apply, map_smul]
  map_zero' := by
    refine Matrix.ext fun j k => ?_
    show S.denseHom T π ((S.Φ.obj c).toFun (S.pre T π 0) j k) = 0
    rw [pre_zero, map_zero, Matrix.zero_apply, map_zero]
  map_add' b b' := by
    refine Matrix.ext fun j k => ?_
    show S.denseHom T π ((S.Φ.obj c).toFun (S.pre T π (b + b')) j k) =
      S.denseHom T π ((S.Φ.obj c).toFun (S.pre T π b) j k) +
        S.denseHom T π ((S.Φ.obj c).toFun (S.pre T π b') j k)
    rw [pre_add, map_add, Matrix.add_apply, map_add]
  map_mul' b b' := by
    show ((S.Φ.obj c).toFun (S.pre T π (b * b'))).map (S.denseHom T π) =
      ((S.Φ.obj c).toFun (S.pre T π b)).map (S.denseHom T π) *
        ((S.Φ.obj c).toFun (S.pre T π b')).map (S.denseHom T π)
    rw [pre_mul, map_mul]
    exact Matrix.map_mul (f := (S.denseHom T π : S.N₀ →+* T.alg))
  map_star' b := by
    refine Matrix.ext fun j k => ?_
    rw [Matrix.star_apply]
    show S.denseHom T π ((S.Φ.obj c).toFun (S.pre T π (star b)) j k) =
      star (S.denseHom T π ((S.Φ.obj c).toFun (S.pre T π b) k j))
    rw [pre_star, S.Φ_star, Matrix.star_apply, map_star]

/-- The sector of an object at the image of an element of `N₀`. -/
theorem sector_apply (c : D) (x : S.N₀) (j k : (S.Φ.obj c).J) :
    S.sector T π c ⟨S.denseHom T π x, S.apply_mem_dense T π x⟩ j k =
      S.denseHom T π ((S.Φ.obj c).toFun x j k) := by
  show S.denseHom T π ((S.Φ.obj c).toFun (S.pre T π _) j k) = _
  rw [S.pre_eq T π rfl]

/-- The entries of the sector of an object lie in the dense algebra of `N`. -/
theorem sector_mem (c : D) (b : S.dense T π) (j k : (S.Φ.obj c).J) :
    S.sector T π c b j k ∈ S.dense T π :=
  S.apply_mem_dense T π _

/-- The sector of an object multiplies the trace by the dimension of the object. -/
theorem sum_tr_sector (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) (b : S.dense T π) :
    ∑ j, T.tr (S.sector T π c b j j) = dim c * T.tr b := by
  have h1 : ∀ j, T.tr (S.sector T π c b j j) =
      S.τ (S.ι ((S.Φ.obj c).toFun (S.pre T π b) j j)) := fun j => hπ _
  rw [Finset.sum_congr rfl fun j _ => h1 j, S.Φ_trace c, ← hπ]
  exact congrArg (fun y => (dim c : ℂ) * T.tr y) (S.denseHom_pre T π b)

/-- The sector of an object extends to the von Neumann algebra `N`. -/
theorem exists_isSectorExtension (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) :
    ∃ Ψ : (T.Space →L[ℂ] T.Space) →
        Matrix (S.Φ.obj c).J (S.Φ.obj c).J (T.Space →L[ℂ] T.Space),
      T.IsSectorExtension (S.dense T π) (S.sector T π c) Ψ ∧
      (∀ x ∈ S.vnN T π, Ψ (star x) = star (Ψ x) ∧
        ∑ j, ⟪T.Ω, Ψ x j j T.Ω⟫_ℂ = dim c * ⟪T.Ω, x T.Ω⟫_ℂ) ∧
      (∀ x ∈ S.vnN T π, ∀ y ∈ S.vnN T π, Ψ (x * y) = Ψ x * Ψ y ∧ Ψ (x + y) = Ψ x + Ψ y) ∧
      ∀ (z : ℂ), ∀ x ∈ S.vnN T π, Ψ (z • x) = z • Ψ x := by
  obtain ⟨Ψ, h, -, h2, h3, h4⟩ := TracialData.exists_sectorExtension (S.dense T π)
    (S.levelN T π) (fun m n h => StarSubalgebra.map_mono (S.Nl_mono h))
    (S.finiteDimensional_levelN T π)
    (fun b hb => (S.mem_dense_iff_exists_mem_levelN T π b).1 hb) (S.sector T π c)
    (S.sector_mem T π c) (dim c) (S.sum_tr_sector T π hπ c)
  exact ⟨Ψ, h, h2, h3, h4⟩

/-- The extension to `N` of the sector of an object, as a map of operators into matrices of
operators. -/
noncomputable def extFun (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) :
    (T.Space →L[ℂ] T.Space) → Matrix (S.Φ.obj c).J (S.Φ.obj c).J (T.Space →L[ℂ] T.Space) :=
  Classical.choose (S.exists_isSectorExtension T π hπ c)

/-- The map `Subfactor.SectorModel.extFun` extends the sector of the object continuously at the
trace vector. -/
theorem isSectorExtension_extFun (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) :
    T.IsSectorExtension (S.dense T π) (S.sector T π c) (S.extFun T π hπ c) :=
  (Classical.choose_spec (S.exists_isSectorExtension T π hπ c)).1

/-- The extension of the sector of an object maps `N` into the matrices over `N`. -/
theorem extFun_mem (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) {x : T.Space →L[ℂ] T.Space}
    (hx : x ∈ S.vnN T π) (j k : (S.Φ.obj c).J) : S.extFun T π hπ c x j k ∈ S.vnN T π :=
  (S.isSectorExtension_extFun T π hπ c).1 x hx j k

/-- The extension of the sector of an object respects adjoints on `N`. -/
theorem extFun_star (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) {x : T.Space →L[ℂ] T.Space}
    (hx : x ∈ S.vnN T π) : S.extFun T π hπ c (star x) = star (S.extFun T π hπ c x) :=
  ((Classical.choose_spec (S.exists_isSectorExtension T π hπ c)).2.1 x hx).1

/-- The extension of the sector of an object is multiplicative on `N`. -/
theorem extFun_mul (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) {x y : T.Space →L[ℂ] T.Space}
    (hx : x ∈ S.vnN T π) (hy : y ∈ S.vnN T π) :
    S.extFun T π hπ c (x * y) = S.extFun T π hπ c x * S.extFun T π hπ c y :=
  ((Classical.choose_spec (S.exists_isSectorExtension T π hπ c)).2.2.1 x hx y hy).1

/-- The extension of the sector of an object is additive on `N`. -/
theorem extFun_add (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) {x y : T.Space →L[ℂ] T.Space}
    (hx : x ∈ S.vnN T π) (hy : y ∈ S.vnN T π) :
    S.extFun T π hπ c (x + y) = S.extFun T π hπ c x + S.extFun T π hπ c y :=
  ((Classical.choose_spec (S.exists_isSectorExtension T π hπ c)).2.2.1 x hx y hy).2

/-- The extension of the sector of an object is homogeneous on `N`. -/
theorem extFun_smul (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) (z : ℂ)
    {x : T.Space →L[ℂ] T.Space} (hx : x ∈ S.vnN T π) :
    S.extFun T π hπ c (z • x) = z • S.extFun T π hπ c x :=
  (Classical.choose_spec (S.exists_isSectorExtension T π hπ c)).2.2.2 z x hx

/-- The extension of the sector of an object at the operator of an element of `N₀`. -/
theorem extFun_rep (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) (x : S.N₀)
    (j k : (S.Φ.obj c).J) :
    S.extFun T π hπ c (T.rep (S.denseHom T π x)) j k =
      T.rep (S.denseHom T π ((S.Φ.obj c).toFun x j k)) := by
  rw [← S.sector_apply T π c x j k]
  exact (S.isSectorExtension_extFun T π hπ c).apply_rep
    ⟨S.denseHom T π x, S.apply_mem_dense T π x⟩ j k

/-! ### The extension over a copy of `N`

The constructions are made over an algebra `A` with an injective homomorphism `op` onto `N`; in
the application `A` is `N` as a subalgebra of `R`. -/

section Copy

variable {A : Type*} [Ring A] [Algebra ℂ A] (op : A →ₐ[ℂ] T.Space →L[ℂ] T.Space)

/-- The extension to `N` of the sector of an object, as a homomorphism that need not respect the
unit of a copy `A` of `N` into the matrices over `A`. -/
noncomputable def extOf (hπ : ∀ x, T.tr (π x) = S.τ x) (hop : Function.Injective op)
    (hmem : ∀ y, op y ∈ S.vnN T π) (hsurj : ∀ x ∈ S.vnN T π, ∃ y, op y = x) (c : D) :
    A →ₙₐ[ℂ] Matrix (S.Φ.obj c).J (S.Φ.obj c).J A :=
  Sect.liftHom op (S.extFun T π hπ c) hop
    (fun y j l => hsurj _ (S.extFun_mem T π hπ c (hmem y) j l))
    (fun y y' => S.extFun_add T π hπ c (hmem y) (hmem y'))
    (fun y y' => S.extFun_mul T π hπ c (hmem y) (hmem y'))
    (fun z y => S.extFun_smul T π hπ c z (hmem y))

/-- The operators of the entries of `Subfactor.SectorModel.extOf`. -/
theorem extOf_map (hπ : ∀ x, T.tr (π x) = S.τ x) (hop : Function.Injective op)
    (hmem : ∀ y, op y ∈ S.vnN T π) (hsurj : ∀ x ∈ S.vnN T π, ∃ y, op y = x) (c : D) (y : A) :
    (S.extOf T π op hπ hop hmem hsurj c y).map op = S.extFun T π hπ c (op y) :=
  Sect.liftHom_map _ _ _ _ _ _ _ y

/-- The extension of the sector of an object extends it along the map `j` of `N₀` into the copy
of `N`. -/
theorem extOf_apply (hπ : ∀ x, T.tr (π x) = S.τ x) (hop : Function.Injective op)
    (hmem : ∀ y, op y ∈ S.vnN T π) (hsurj : ∀ x ∈ S.vnN T π, ∃ y, op y = x)
    (j : S.N₀ →ₐ[ℂ] A) (hj : ∀ x, op (j x) = T.rep (S.denseHom T π x)) (c : D) (x : S.N₀) :
    S.extOf T π op hπ hop hmem hsurj c (j x) = ((S.Φ.obj c).toFun x).map j := by
  refine Matrix.ext fun i l => hop ?_
  have h := congrFun (congrFun (S.extOf_map T π op hπ hop hmem hsurj c (j x)) i) l
  rw [Matrix.map_apply] at h
  rw [h, hj, Matrix.map_apply, hj]
  exact S.extFun_rep T π hπ c x i l

/-- Continuity at the trace vector of the extension of the sector of an object. -/
theorem tendsto_vec_extOf (hπ : ∀ x, T.tr (π x) = S.τ x) (hop : Function.Injective op)
    (hmem : ∀ y, op y ∈ S.vnN T π) (hsurj : ∀ x ∈ S.vnN T π, ∃ y, op y = x) (c : D) (y : A)
    (b : ℕ → S.N₀)
    (hb : Tendsto (fun n => T.vec (S.denseHom T π (b n))) atTop (𝓝 (op y T.Ω)))
    (i l : (S.Φ.obj c).J) :
    Tendsto (fun n => T.vec (S.denseHom T π ((S.Φ.obj c).toFun (b n) i l))) atTop
      (𝓝 (op (S.extOf T π op hπ hop hmem hsurj c y i l) T.Ω)) := by
  have h := (S.isSectorExtension_extFun T π hπ c).2 (op y) (hmem y)
    (fun n => ⟨S.denseHom T π (b n), S.apply_mem_dense T π (b n)⟩) hb i l
  have e : op (S.extOf T π op hπ hop hmem hsurj c y i l) = S.extFun T π hπ c (op y) i l :=
    congrFun (congrFun (S.extOf_map T π op hπ hop hmem hsurj c y) i) l
  rw [e]
  refine h.congr fun n => ?_
  rw [S.sector_apply T π c (b n) i l]

/-- A sector of the copy `A` of `N` is admissible when it is, through `op`, the continuous
extension of a sector of the dense algebra of `N`. -/
def IsAdmissible (X : Sect ℂ A) : Prop :=
  ∃ (σ : S.dense T π →⋆ₙₐ[ℂ] Matrix X.J X.J T.alg)
    (Ψ : (T.Space →L[ℂ] T.Space) → Matrix X.J X.J (T.Space →L[ℂ] T.Space)),
    (∀ b j k, σ b j k ∈ S.dense T π) ∧ T.IsSectorExtension (S.dense T π) σ Ψ ∧
      ∀ y : A, (X.toFun y).map op = Ψ (op y)

/-- The unit sector is admissible. -/
theorem isAdmissible_unit : S.IsAdmissible T π op (𝟙_ (Sect ℂ A)) :=
  ⟨(S.dense T π).unitSector, fun x => Matrix.of fun _ _ => x, fun b _ _ => b.2,
    TracialData.isSectorExtension_unitSector _, fun _ => rfl⟩

/-- The tensor product of two admissible sectors is admissible. -/
theorem IsAdmissible.tensor {X Y : Sect ℂ A} (hX : S.IsAdmissible T π op X)
    (hY : S.IsAdmissible T π op Y) : S.IsAdmissible T π op (X ⊗ Y) := by
  obtain ⟨σ, Ψ, hσ, h, hX⟩ := hX
  obtain ⟨σ', Ψ', hσ', h', hY⟩ := hY
  exact ⟨StarSubalgebra.compSector σ hσ σ', fun x => Matrix.of fun p q => Ψ' (Ψ x p.1 q.1) p.2 q.2,
    fun b p q => hσ' _ _ _, h.compSector h' hσ, Sect.tensorObj_map_eq op hX hY⟩

/-- An intertwining relation between two admissible sectors that holds on the image of `N₀`
holds on all of the copy of `N`. -/
theorem IsAdmissible.mul_eq_mul {X Y : Sect ℂ A} (hX : S.IsAdmissible T π op X)
    (hY : S.IsAdmissible T π op Y) (hop : Function.Injective op)
    (hmem : ∀ y, op y ∈ S.vnN T π) (j : S.N₀ →ₐ[ℂ] A)
    (hj : ∀ x, op (j x) = T.rep (S.denseHom T π x)) (M : Matrix Y.J X.J A)
    (hM : ∀ x, M * X.toFun (j x) = Y.toFun (j x) * M) (y : A) :
    M * X.toFun y = Y.toFun y * M := by
  obtain ⟨σ, Ψ, -, h, hX⟩ := hX
  obtain ⟨σ', Ψ', -, h', hY⟩ := hY
  refine Sect.mul_eq_mul_of_map op hop hX hY M y ?_
  refine h.mul_eq_mul h' (T := M.map op)
    (fun i l => TracialData.subAlg_le_vnAlg _ (hmem (M i l))) (fun b => ?_) (hmem y)
  have hb : op (j (S.pre T π b)) = T.rep b := by rw [hj, S.denseHom_pre]
  have e1 : (σ b).map T.rep = Ψ (op (j (S.pre T π b))) := by
    rw [hb]
    exact Matrix.ext fun i l => (h.apply_rep b i l).symm
  have e2 : (σ' b).map T.rep = Ψ' (op (j (S.pre T π b))) := by
    rw [hb]
    exact Matrix.ext fun i l => (h'.apply_rep b i l).symm
  rw [e1, e2]
  exact Sect.map_mul_eq_of_mul_eq op hX hY M _ (hM _)

/-- The extension data of the sector functor to a copy `A` of `N`: the extended homomorphisms
are the continuous extensions of the sectors of the objects, and the admissible sectors are
the continuous extensions of sectors of the dense algebra. -/
noncomputable def extensionOf (hπ : ∀ x, T.tr (π x) = S.τ x) (hop : Function.Injective op)
    (hmem : ∀ y, op y ∈ S.vnN T π) (hsurj : ∀ x ∈ S.vnN T π, ∃ y, op y = x)
    (j : S.N₀ →ₐ[ℂ] A) (hj : ∀ x, op (j x) = T.rep (S.denseHom T π x)) :
    Sect.Extension S.Φ j where
  ext := S.extOf T π op hπ hop hmem hsurj
  ext_apply := S.extOf_apply T π op hπ hop hmem hsurj j hj
  Adm := S.IsAdmissible T π op
  adm_unit := S.isAdmissible_unit T π op
  adm_tensor _ _ hX hY := hX.tensor S T π op hY
  adm_ext c := ⟨S.sector T π c, S.extFun T π hπ c, S.sector_mem T π c,
    S.isSectorExtension_extFun T π hπ c, S.extOf_map T π op hπ hop hmem hsurj c⟩
  persist _ _ hX hY M hM y := hX.mul_eq_mul S T π op hY hop hmem j hj M hM y

end Copy

end SectorModel

end Subfactor
