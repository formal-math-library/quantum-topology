import Canon.Lemmas.PDG.Morita.FrameTensor
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Lemmas.PDG.Morita.MapsFunctor
import Canon.Published3.PDG.Ground
import Canon.Published3.PDG.HomComplex
import Canon.Published3.PDG.Tensor

/-!
# The equivariant maps of a matrix frame

A matrix frame in a p-DG algebra `A` is a finite p-complex `U` whose endomorphisms map to `A`. The
endomorphisms form a p-DG algebra, `U` is a p-DG module over it, and so is every p-DG module `M`
over `A`. The equivariant maps from `U` to `M` in the proofs are the maps of modules over this
algebra, and their differential is the official one. The differential on the tensor product of two
spaces of equivariant maps is that of the official tensor product of p-complexes.

## Main results

* `Published3.Links.MatrixFrame.mapsD_eq`
* `Published3.Links.MatrixFrame.tensorMapsD_eq`
-/

noncomputable section

open Module

namespace Published3.Links.MatrixFrame

universe u

section Basis

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {κ : Type*}
  (b : Basis κ k V) (d : κ → ℤ)

/-- The span of the basis vectors of degree `n`. -/
def piece (n : ℤ) : Submodule k V :=
  Submodule.span k (b '' {i | d i = n})

/-- A space is the direct sum of the spans of the basis vectors of each degree. -/
theorem isInternal_piece : DirectSum.IsInternal (piece b d) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine (b.linearIndependent.disjoint_span_image (s := {i | d i = n}) (t := {i | d i ≠ n})
      (Set.disjoint_left.2 fun i h h' => h' h)).mono_right (iSup₂_le fun m hm => ?_)
    exact Submodule.span_mono (Set.image_mono fun i (hi : d i = m) h => hm (hi.symm.trans h))
  · rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (d i) (Submodule.subset_span ⟨i, rfl, rfl⟩)

/-- The endomorphisms that raise the degrees by `n`. -/
def endPiece (n : ℤ) : Submodule k (Module.End k V) :=
  ⨅ l, (piece b d (d l + n)).comap (LinearMap.applyₗ (b l))

variable {b d}

/-- An endomorphism has degree `n` when its values on the basis have degrees raised by `n`. -/
theorem mem_endPiece {n : ℤ} {e : Module.End k V} :
    e ∈ endPiece b d n ↔ ∀ l, e (b l) ∈ piece b d (d l + n) := by
  simp [endPiece]

/-- An endomorphism of degree `n` raises the degrees of all homogeneous vectors by `n`. -/
theorem apply_mem {n m : ℤ} {e : Module.End k V} (he : e ∈ endPiece b d n) {v : V}
    (hv : v ∈ piece b d m) : e v ∈ piece b d (m + n) := by
  refine (Submodule.span_le.2 ?_ : piece b d m ≤ (piece b d (m + n)).comap e) hv
  rintro _ ⟨l, rfl, rfl⟩
  exact mem_endPiece.1 he l

/-- Degrees add under composition. -/
theorem mul_mem_endPiece {i j : ℤ} {e f : Module.End k V} (he : e ∈ endPiece b d i)
    (hf : f ∈ endPiece b d j) : e * f ∈ endPiece b d (i + j) :=
  mem_endPiece.2 fun l => by
    rw [add_comm i, ← add_assoc]
    exact apply_mem he (mem_endPiece.1 hf l)

/-- The endomorphisms of degree `n` are the combinations of the matrix units of degree `n`. -/
theorem endPiece_eq [Fintype κ] [DecidableEq κ] :
    endPiece b d = piece b.end (fun x => d x.1 - d x.2) := by
  have hr (e : Module.End k V) (i l : κ) : b.end.repr e (i, l) = b.repr (e (b l)) i := by
    rw [b.end_repr_apply]
    simp [Matrix.stdBasis, LinearMap.toMatrix_apply]
  ext n e
  simp only [mem_endPiece, piece, b.mem_span_image, b.end.mem_span_image, Set.subset_def,
    Finset.mem_coe, Finsupp.mem_support_iff, Prod.forall, hr]
  exact ⟨fun h i l hi => sub_eq_iff_eq_add'.2 (h l i hi),
    fun h l i hi => sub_eq_iff_eq_add'.1 (h i l hi)⟩

end Basis

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
  {A A' : _root_.PDG.Alg k p δ} (D : _root_.PDG.MatrixFrame A) (D' : _root_.PDG.MatrixFrame A')

/-- The endomorphisms of the p-complex of a frame as a p-DG algebra. -/
def endAlg : _root_.PDG.Alg k p δ where
  carrier := Module.End k D.U
  grading := endPiece D.basis D.deg
  d := LinearMap.mulLeft k D.dU - LinearMap.mulRight k D.dU
  isPDGAlgebra :=
    { graded :=
        { one_mem := mem_endPiece.2 fun l => Submodule.subset_span ⟨l, (add_zero _).symm, rfl⟩
          mul_mem := fun _ _ _ _ => mul_mem_endPiece }
      isInternal := by
        classical
        rw [endPiece_eq]
        exact isInternal_piece _ _
      leibniz := fun e f => by
        simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        noncomm_ring
      map_mem := fun i e he => by
        have hd : D.dU ∈ endPiece D.basis D.deg δ := mem_endPiece.2 D.dU_mem
        exact sub_mem (add_comm δ i ▸ mul_mem_endPiece hd he) (mul_mem_endPiece he hd)
      pow_eq_zero := by
        let E := Module.End k D.U
        obtain ⟨r, hr⟩ := (LinearMap.commute_mulLeft_right (R := k) D.dU
          (-D.dU)).exists_add_pow_prime_eq (Fact.out : p.Prime)
        have hp : (p : Module.End k E) = 0 := by
          rw [← map_natCast (algebraMap k (Module.End k E)), CharP.cast_eq_zero, map_zero]
        have hd : LinearMap.mulLeft k D.dU - LinearMap.mulRight k D.dU =
            LinearMap.mulLeft k D.dU + LinearMap.mulRight k (-D.dU) :=
          LinearMap.ext fun e => by simp [sub_eq_add_neg]
        rw [hd, hr, hp, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, neg_pow, D.dU_pow]
        simp }

/-- The p-complex of a frame as a p-DG module over its endomorphisms. -/
def frameMod : _root_.PDG.Mod (endAlg D) :=
  letI : Module (endAlg D).carrier D.U := inferInstanceAs (Module (Module.End k D.U) D.U)
  haveI : IsScalarTower k (endAlg D).carrier D.U := ⟨fun _ _ _ => rfl⟩
  { carrier := D.U
    grading := piece D.basis D.deg
    d := D.dU
    isInternal := isInternal_piece _ _
    smul_mem := fun i j e u he hu => by
      rw [add_comm]
      exact apply_mem he hu
    map_mem := fun i u hu => apply_mem (mem_endPiece.2 D.dU_mem) hu
    leibniz := fun (e : Module.End k D.U) u => by
      change D.dU (e u) = (D.dU * e - e * D.dU) u + e (D.dU u)
      simp
    pow_eq_zero := D.dU_pow }

/-- A p-DG module over the algebra of a frame as a p-DG module over the endomorphisms. -/
def restrictMod (M : _root_.PDG.Mod A) : _root_.PDG.Mod (endAlg D) :=
  letI : Module (endAlg D).carrier M.carrier := Module.compHom M.carrier D.j.toRingHom
  haveI : IsScalarTower k (endAlg D).carrier M.carrier := ⟨fun c (e : Module.End k D.U) m => by
    change D.j (c • e) • m = c • D.j e • m
    rw [map_smul, smul_assoc]⟩
  { carrier := M.carrier
    grading := M.grading
    d := M.d
    isInternal := M.isInternal
    smul_mem := fun i j e m he hm => by
      classical
      have h : endPiece D.basis D.deg i ≤ (A.grading i).comap D.j.toLinearMap := by
        rw [endPiece_eq, piece, Submodule.span_le]
        rintro _ ⟨⟨r, s⟩, rfl, rfl⟩
        have hrs : D.basis.end (r, s) = (D.basis.coord s).smulRight (D.basis r) :=
          D.basis.ext fun l => by simp [Basis.end_apply_apply, Finsupp.single_apply, eq_comm]
        rw [hrs]
        exact D.j_mem r s
      exact M.smul_mem (h he) hm
    map_mem := M.map_mem
    leibniz := D.leibniz_units M
    pow_eq_zero := M.pow_eq_zero }

/-- The equivariant maps of the proofs are the maps of modules over the endomorphisms. -/
def mapsEquiv (M : _root_.PDG.Mod A) :
    ((frameMod D).carrier →ₗ[(endAlg D).carrier] (restrictMod D M).carrier) ≃ₗ[k] D.maps M where
  toFun f := ⟨f.restrictScalars k, fun e u => f.map_smul (e : Module.End k D.U) u⟩
  invFun g := { g.1 with map_smul' := g.2 }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The differential on equivariant maps** is that of the official p-complex of the maps of
modules over the endomorphisms of the frame. -/
theorem mapsD_eq (M : _root_.PDG.Mod A)
    (f : (PDG.homComplex (frameMod D) (restrictMod D M)).carrier) :
    D.mapsD M (mapsEquiv D M f.1) =
      mapsEquiv D M ((PDG.homComplex (frameMod D) (restrictMod D M)).d f).1 :=
  rfl

/-- **The differential on a tensor product of equivariant maps** is that of the official tensor
product of their p-complexes. -/
theorem tensorMapsD_eq (M : _root_.PDG.Mod A) (M' : _root_.PDG.Mod A') :
    D.tensorMapsD D' M M' =
      (PDG.tensor (D.mapsMod (_root_.PDG.Ground.bijective_algebraMap k p δ) M)
        (D'.mapsMod (_root_.PDG.Ground.bijective_algebraMap k p δ) M')).d :=
  rfl

end Published3.Links.MatrixFrame
