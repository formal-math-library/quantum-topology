/-
The signed count of preimages as an integral for the volume of a frame.
-/
import Canon.Lemmas.Analysis.JacobianDegree
import Canon.Lemmas.Manifold.FrameJacobianIntegral

/-!
# Maps from a manifold with a frame to the model space

Let `F` be smooth on an open set `W` of a manifold with a frame `e`, with values in the model
vector space with a basis `b`; its Jacobian is the determinant in `b` of the derivatives of `F`
along the frame.  The critical values are null, and near a regular value over which `F` is proper
the integral of `g ∘ F` times the Jacobian is an integer times the integral of `g`: in a chart
around each preimage this is the degree of a map of the model space over a small ball.

## Main results

* `Manifold.exists_int_setIntegral_comp_mul_det`: the signed count of the preimages.
-/
