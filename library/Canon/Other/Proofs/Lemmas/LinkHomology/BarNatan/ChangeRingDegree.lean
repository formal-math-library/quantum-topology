import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Homogeneous

/-!
# Change of coefficients and degrees

A change of coefficients keeps the degrees of combinations of cobordisms without dots.

## Main results

* `Canon.BarNatan.UndottedCob.changeRing_map_mem_homDegree`.
-/

noncomputable section

open CategoryTheory

namespace Canon.BarNatan.UndottedCob

/-- Change of coefficients keeps degrees. -/
theorem changeRing_map_mem_homDegree {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} {X Y : UndottedCob R n} {d : ℤ} {x : X ⟶ Y}
    (hx : x ∈ homDegree R d X Y) :
    (UndottedCob.changeRing f n).map x ∈
      homDegree S d ((UndottedCob.changeRing f n).obj X) ((UndottedCob.changeRing f n).obj Y) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [Functor.map_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    rw [changeRing_map_smul]
    exact Submodule.smul_mem _ _ ha
  | mem z hz =>
    obtain ⟨g, hg, rfl, rfl⟩ := hz
    rw [changeRing_map_ofCobordism]
    exact ofCobordism_mem_homDegree _ _

end Canon.BarNatan.UndottedCob

end
