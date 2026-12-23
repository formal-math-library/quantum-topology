import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-!
# Commutators of elements that centralise a kernel

Let `f : G → M` be a homomorphism of groups and call an element of `G` central when it commutes
with the kernel of `f`. The commutator of two central elements depends only on their images, and
conjugation by an element whose image commutes with those images fixes it.
-/

namespace MonoidHom

variable {G M : Type*} [Group G] [Group M] (f : G →* M)

/-- The element commutes with every element of the kernel. -/
def CentralisesKer (a : G) : Prop :=
  ∀ z, f z = 1 → Commute a z

variable {f}

theorem CentralisesKer.mul {a b : G} (ha : f.CentralisesKer a) (hb : f.CentralisesKer b) :
    f.CentralisesKer (a * b) :=
  fun z hz => (ha z hz).mul_left (hb z hz)

theorem CentralisesKer.inv {a : G} (ha : f.CentralisesKer a) : f.CentralisesKer a⁻¹ :=
  fun z hz => Commute.inv_left (ha z hz)

/-- A conjugate of a central element is central, as the kernel is normal. -/
theorem CentralisesKer.conj {a : G} (ha : f.CentralisesKer a) (g : G) :
    f.CentralisesKer (g * a * g⁻¹) := fun z hz => by
  have h := ha (g⁻¹ * z * g) (by simp [hz])
  show g * a * g⁻¹ * z = z * (g * a * g⁻¹)
  calc g * a * g⁻¹ * z = g * (a * (g⁻¹ * z * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * z * g) * a) * g⁻¹ := by rw [h.eq]
    _ = z * (g * a * g⁻¹) := by group

/-- Two central elements with one image differ by an element of the kernel that commutes with all
central elements. -/
theorem exists_eq_mul_ker {a a' : G} (h : f a' = f a) : ∃ z, f z = 1 ∧ a' = a * z :=
  ⟨a⁻¹ * a', by simp [h], by group⟩

/-- The commutator of central elements depends only on their images. -/
theorem commutator_eq_of_apply_eq {a a' b b' : G} (ha : f.CentralisesKer a)
    (ha' : f.CentralisesKer a') (hb' : f.CentralisesKer b')
    (hfa : f a' = f a) (hfb : f b' = f b) :
    a' * b' * a'⁻¹ * b'⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  obtain ⟨z, hz, rfl⟩ := exists_eq_mul_ker hfa
  obtain ⟨w, hw, rfl⟩ := exists_eq_mul_ker hfb
  have h1 : Commute (b * w) z := hb' z hz
  have h2 : Commute a w := ha w hw
  calc a * z * (b * w) * (a * z)⁻¹ * (b * w)⁻¹
      = a * (z * (b * w)) * z⁻¹ * a⁻¹ * (b * w)⁻¹ := by group
    _ = a * ((b * w) * z) * z⁻¹ * a⁻¹ * (b * w)⁻¹ := by rw [h1.eq]
    _ = a * b * (w * a⁻¹) * w⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * w) * w⁻¹ * b⁻¹ := by rw [h2.inv_left.eq]
    _ = a * b * a⁻¹ * b⁻¹ := by group

/-- Conjugation by an element whose image commutes with those of two central elements fixes their
commutator. -/
theorem conj_commutator {a b g : G} (ha : f.CentralisesKer a) (hb : f.CentralisesKer b)
    (hga : Commute (f g) (f a)) (hgb : Commute (f g) (f b)) :
    g * (a * b * a⁻¹ * b⁻¹) * g⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have key := commutator_eq_of_apply_eq (a := a) (b := b) ha (ha.conj g) (hb.conj g)
    (by rw [map_mul, map_mul, map_inv, hga.eq, mul_inv_cancel_right])
    (by rw [map_mul, map_mul, map_inv, hgb.eq, mul_inv_cancel_right])
  conv_rhs => rw [← key]
  group

/-- A conjugate of an element centralising the kernel depends only on the image of the conjugating
element, when that element is central. -/
theorem conj_eq_of_apply_eq {c a a' : G} (hc : f.CentralisesKer c) (h : f a' = f a) :
    a' * c * a'⁻¹ = a * c * a⁻¹ := by
  obtain ⟨z, hz, rfl⟩ := exists_eq_mul_ker h
  calc a * z * c * (a * z)⁻¹ = a * (z * c) * z⁻¹ * a⁻¹ := by group
    _ = a * (c * z) * z⁻¹ * a⁻¹ := by rw [(hc z hz).eq]
    _ = a * c * a⁻¹ := by group

end MonoidHom
